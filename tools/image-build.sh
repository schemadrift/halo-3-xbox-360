#!/bin/bash
# image-build.sh [OUT_DIR] [UNIT.cpp ...]: full-image /LTCG build compared byte-for-byte against retail.
# With units: each unit's functions (its "... from the records 0x<rva> ..." list) compiled from the
# unit, strict (WPL_STRICT=1: no source scaffolding), at their retail addresses; every other byte retail's. Prints
# the unit functions that are not identical.
#   1. wpl links the image: today every function and datum from retail's bytes (--stubs-only); real imports from the
#      XDK import libraries in retail's import order (WPL_IMPORTS, WPL_LINK_LIBS), .rdata laid out around the
#      linker's own records as retail's link did; no .reloc/.idata/.XBLD blobs (the linker makes .idata; imagexex
#      discards them and lays the resources there).
#   2. imagexex converts it to an XEX with retail's 7 resource sections (from retail's base file), in retail's order
#      and protections.
#   3. debugnames-rs extracts the base file; it is compared with local/reference/default.pe byte for byte, by region.
# Uses local/wpl/wpl-image, the one installed wpl (local/wpl/VERSION-image), unless WPL is set.
# Scratch in OUT_DIR (default tmp/image).
R=$(cd "$(dirname "$0")/.." && pwd); cd $R
# Concurrency slots (default 16; IMAGE_SLOT=judge uses a dedicated slot).
mkdir -p local/image/slots
if [ -n "$IMAGE_SLOT" ]; then
  # a named slot of its own (IMAGE_SLOT=judge: acceptance does not queue behind the agents' builds)
  exec 7>local/image/slots/$IMAGE_SLOT; flock 7
else
while :; do
  for s in $(seq 1 ${IMAGE_SLOTS:-16}); do exec 7>local/image/slots/$s; flock -n 7 && break 2; exec 7>&-; done
  sleep 2
done
fi
O=${1:-tmp/image}; shift; mkdir -p $O/res
src=(); data_src=(); rvas=()
if [ $# -gt 0 ]; then
  mapfile -t resolved < <(realpath -- "$@")
  rel_files=()
  for F in "${resolved[@]}"; do rel_files+=("${F#$R/}"); done
  while IFS=$'\t' read -r kind a b; do
    if [ "$kind" = ERR ]; then
      echo "image-build: no member list in ${!a}"
      exit 2
    elif [ "$kind" = DATA ]; then
      data_src+=(--data-source "$a")
      continue
    fi
    src+=(--source "$a=$b")
    rvas+=("$a")
  done < <(awk '
    BEGINFILE { file_idx++; found = 0; empty = 0; code = 0 }
    $0 !~ /^[[:space:]]*(\/\/.*)?$/ { code = 1 }
    empty { next }
    match($0, /from the records .*/) {
      s = substr($0, RSTART, RLENGTH)
      if (FNR <= 5 && $0 ~ /^[[:space:]]*\/\// && s ~ /^from the records none[[:space:]]*$/) {
        # Explicitly retired units must contain no source to compile.
        empty = 1
        found = 1
        next
      }
      if (FNR <= 5 && $0 ~ /^[[:space:]]*\/\// && s ~ /^from the records data[[:space:]]*$/) {
        # Data-only units own placed retail data without function records.
        print "DATA\t" FILENAME
        found = 1
        nextfile
      }
      n = split(s, tok, " ")
      for (i = 4; i <= n; i++) {
        if (tok[i] ~ /^0x[0-9a-f]+$/) {
          print "OK\t" tok[i] "\t" FILENAME
          found = 1
        }
      }
      nextfile
    }
    ENDFILE {
      if (!found || (empty && code)) { print "ERR\t" file_idx; exit }
    }
  ' "${rel_files[@]}")
fi
mode=(--stubs-only); [ ${#rvas[@]} -gt 0 -o ${#data_src[@]} -gt 0 ] && mode=("${src[@]}" "${data_src[@]}" "${rvas[@]}")
strict=(); [ ${#rvas[@]} -gt 0 -o ${#data_src[@]} -gt 0 ] && strict=(WPL_STRICT=1 WPL_DEDUP= WPL_PRIVATE=/dev/null WPL_PRIVATE_FRESH=1 WPL_NO_TAIL=1 WPL_LAYOUT_TRIES=${WPL_LAYOUT_TRIES:-1} WPL_NATIVE_ONLY=${IMAGE_NATIVE_TSV:-$R/metadata/matching/native.tsv})
B=${WPL:-local/wpl/wpl-image}; L=$R/local/xdk/XDK/lib/xbox; P=local/reference/default.pe
export WINEPREFIX=$(realpath "$R/local/wine") WINEDEBUG=-all
W() { echo "Z:$(realpath "$1" | tr '/' '\\')"; }
# retail's import address table, in order: names from the XDK import libraries' ordinals (made once)
if [ ! -s $O/imports.txt ]; then
  for lib in xboxkrnl xapilib; do
    llvm-ar p $L/$lib.lib > $O/$lib.members
    perl -0777 -ne 'while (/\x00\x00\xff\xff(?=.{12}(..).{2}([^\x00]*)\x00([^\x00]*)\x00)/sg) { pos() -= 3; ($o, $s, $d) = (unpack("v", $1), $2, $3); utf8::encode($s); utf8::encode($d); print "$d\t$o\t$s\n"; }' $O/$lib.members
  done > $O/ordinals.tsv
  e=$(od -An -tu4 -j 60 -N4 $P | tr -d ' '); iat=$(od -An -tu4 -j $((e+24+96+8*12)) -N4 $P | tr -d ' '); n=$(od -An -tu4 -j $((e+24+96+8*12+4)) -N4 $P | tr -d ' ')
  od -An -v -tx4 --endian=big -w4 -j $iat -N $n $P | awk 'FNR==NR{if($1 ~ /^xam/) xam[$2]=$3; else krnl[$2]=$3; next} $1!="00000000"{w=strtonum("0x"$1); lib=int(w/65536); ord=w%65536; print (lib==0)?xam[ord]:krnl[ord]}' FS='\t' $O/ordinals.tsv FS=' ' - > $O/imports.txt
fi
# retail's resource sections (name, address, size, protection; imagexex lays them out in reverse order of the command line)
RES="00:83290000:138:RW_ENCRYPTED 01:83280000:A000:RO_ENCRYPTED obstr_qn:83270C00:437:RO occl_qn:83270780:449:RO mix_l360:83270500:210:RO radio_qn:83270000:491:RO 4D5307E6:831DF900:87810:RW"
secs=()
for r in $RES; do
  IFS=: read n a s p <<< "$r"
  [ -s $O/res/$n.bin ] || dd if=$P of=$O/res/$n.bin bs=4096 iflag=skip_bytes,count_bytes skip=$((0x$a - 0x82000000)) count=$((0x$s)) 2>/dev/null
  secs+=("/section:$n=$(W $O/res/$n.bin),$p")
done
# 1. link
rm -f $O/link.tsv $O/image.xex $O/image.pe $O/link/probe.log
env "${strict[@]}" WPL_IMAGE_REPORT=1 WPL_STAMP=$R/metadata/matching/stamp.tsv WPL_NO_RELOC_BLOB=1 WPL_IMPORTS=$R/$O/imports.txt WPL_LINK_LIBS=$L/xapilib.lib,$L/xboxkrnl.lib WPL_NO_RETRY=1 \
  tools/capped.sh 16G $B "${mode[@]}" --work $O/link --out $O/link.tsv > $O/link.log 2>&1 7>&- || { grep -m3 '^wpl:' $O/link.log; exit 2; }
grep -q "does not compile" $O/link.log && { echo "image-build: UNIT DOES NOT COMPILE (its functions fell back to retail bytes):"; grep -o "error C[0-9]*: [^\\]*" $O/link.log | head -5 | sed "s/^/  /"; }
if [ ${#rvas[@]} -gt 0 ]; then
  echo "image-build: units: $(printf '%s\n' "${rvas[@]}" | sort -u | join -t$'\t' - <(tail -n +2 $O/link.tsv | sort) | awk -F'\t' '{v=($3=="resized")?"resized":($3!=$1?"moved":($4=="0"?"identical":"differs")); c[v]++; if(v=="identical" && $8>0) own++; if(v!="identical") bad=bad" "$1"("v")"} END{for(k in c) printf "%d %s, ", c[k], k; if(own) printf "(%d of them with their own data at the end of the image, addresses mapped consistently) ", own; print bad}')"
fi
grep '^own data: [0-9]* datums checked' $O/link.log | tail -1 | sed 's/^/image-build: /'
# 2. XEX
WIBO_BIN="${WIBO:-$(command -v wibo 2>/dev/null || echo "$HOME/.local/bin/wibo")}"
if [[ "${USE_WINE:-0}" != "1" && -x "$WIBO_BIN" ]]; then
  "$WIBO_BIN" local/xdk/XDK/bin/win32/imagexex.exe 7>&- /nologo /IN:$(W $O/link/wpl.pe) /OUT:$(W $O)\\image.xex /format:raw /TITLEID:0x4D5307E6 "${secs[@]}" > $O/imagexex.log 2>&1
else
  wine local/xdk/XDK/bin/win32/imagexex.exe 7>&- /nologo /IN:$(W $O/link/wpl.pe) /OUT:$(W $O)\\image.xex /format:raw /TITLEID:0x4D5307E6 "${secs[@]}" > $O/imagexex.log 2>&1
fi
[ -s $O/image.xex ] || { tr -d '\r' < $O/imagexex.log | head -3; exit 2; }
# 3. base file, compared
tools/rust/debugnames-rs/target/release/debugnames-rs xex $O/image.xex $O/image.pe > /dev/null 2>&1 || { echo "image-build: extraction failed"; exit 2; }
if cmp -s $O/image.pe $P; then echo "image-build: IDENTICAL to retail ($(stat -L -c %s $P) bytes)"; exit 0; fi
cmp -l $O/image.pe $P 2>/dev/null > $O/cmp.txt
echo "image-build: $(wc -l < $O/cmp.txt) bytes differ ($(stat -c %s $O/image.pe) vs $(stat -L -c %s $P) bytes):"
awk '{a=$1-1; if(a<0x400) r="PE headers"; else if(a<0x8c0) r="import table"; else if(a>=0x2370 && a<0x238c) r="debug directory"; else if(a>=0x58c94 && a<0x58cdc) r="CodeView record"; else if(a<0x5d880) r=".rdata"; else if(a<0x80000) r=".pdata/BINKBSS"; else if(a<0x720000) r=".text/BINK"; else if(a<0x11db600) r=".data"; else if(a<0x11df900) r=".tls etc"; else r="resources"; c[r]++} END{for(k in c) printf "  %6d %s\n", c[k], k}' $O/cmp.txt | sort -rn
rm -f $O/cmp.txt
# .pdata as a set: while units and stubs are mixed, the linker appends LTCG's entries after the stubs' (it does not
# sort .pdata; retail's order comes from the real build's layout), so the order differs by construction. Whether every
# function has retail's entry is what a unit can get wrong.
pd() { od -An -v -tx4 --endian=big -w8 -j $((0x5da00)) -N $((0x1eeb8)) "$1" | sort; }
read -r missing extra < <(comm -3 <(pd $P) <(pd $O/image.pe) | awk -F'\t' '{if ($1 != "") m++; else e++} END {printf "%d %d\n", m+0, e+0}')
echo "image-build: .pdata as a set: $missing retail entries missing, $extra not retail's (the rest is order)"
exit 1
