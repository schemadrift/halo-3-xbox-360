#!/bin/bash
# judge.sh [COMMIT] [--units FILE] [--keep] [--worktree-tables] [--add FILE...]  |  judge.sh --clean DIR
# Cold, hermetic full-image build of COMMIT (default HEAD), verified by local/odin-bin/imagejudge
# against local/reference/default.pe (excusing only metadata/matching/judge-allowances.tsv):
#   1. units: the commit's metadata/matching/units.tsv (--units FILE: one tree-relative path per line, /dev/null for
#      none) plus --add FILE...: candidate units, each a working-tree file under tu/ or tu/LIB/OBJ.cpp=FILE (a staged
#      copy judged as that unit, the working tree untouched), copied into the tree at the unit's
#      path (replacing an accepted unit of that path is allowed), their sha256 recorded;
#      also metadata/matching/opaque-calls.tsv=FILE: candidate opaque-call table;
#   2. a fresh directory local/judge/<UTC>-<sha12>/ (never reused): tree/ = `git archive COMMIT` without local/,
#      tree/local -> local/, the built extractor linked in; a unit (or a header it includes) naming a file of the
#      working tree by absolute path is refused unless that file is the commit's;
#   3. tools/image-build.sh from the tree (it waits for one of the project's build slots) under `env -i` (PATH,
#      HOME, LANG=C.UTF-8, LTCG_NO_CACHE=1, WPL=local/wpl/wpl-image, and XDG_RUNTIME_DIR, which capped.sh's
#      systemd-run needs), into build/;
#   4. imagejudge with the tree's allowance table and data-owners.tsv (--worktree-tables: the working tree's two
#      tables, to judge with tables not yet committed; recorded; the build still uses the commit's): judge.txt;
#   5. judge.json: verdict, units, added files, tables, placed alternates and opaque-call sites, and the sha256 of
#      every input outside the commit, taken before the build and again after it (a change: exit 2); provenance
#      (tools/judge-inputs): whether those project-made inputs are committed in metadata/judge-inputs/ and the tool
#      sources are clean
#      (JUDGE_REQUIRE_CLEAN_TOOLS=1: refuse the run otherwise);
#   6. the large outputs removed, each by name (the tree's files from `git ls-tree`, the images, wpl's blobs and
#      link files); what stays is about 4 MB: judge.json, judge.txt, verdict.json, the logs, and wpl's per-group
#      work directories build/link/{srcs,objs,tu<n>}. --keep keeps everything; --clean DIR cleans a kept run.
# Exit code: imagejudge's (0 PASS, 1 FAIL); 2 input or build error.
# JUDGE_DATA_OWNERS=FILE stages an experimental ownership table into this run
# for both the builder and judge; the checkout's table is never modified.
# WPL_SHARED_BSS=0xVA..0xVA[,0xVA..0xVA] is an explicit, recorded layout opt-in.
R=$(cd "$(dirname "$0")/.." && pwd -P)
die() { echo "judge.sh: $*" >&2; exit 2; }
commit=HEAD; units_arg=; keep=; wtables=; clean=; adds=()
while [ $# -gt 0 ]; do
  case "$1" in
    --units) [ $# -ge 2 ] || die "--units needs a file"; units_arg=$(realpath -e -- "$2") || exit 2; shift 2;;
    --add) shift; [ $# -gt 0 ] && [[ "$1" != --* ]] || die "--add needs unit files"
           while [ $# -gt 0 ] && [[ "$1" != --* ]]; do adds+=("$1"); shift; done;;
    --keep) keep=1; shift;;
    --worktree-tables) wtables=1; shift;;
    --clean) [ $# -ge 2 ] || die "--clean needs a judge directory"; clean=$2; shift 2;;
    -h|--help) sed -n '2,29p' "$0"; exit 0;;
    -*) die "unknown option $1";;
    *) commit=$1; shift;;
  esac
done
# --add: working-tree files under tu/ or include/ (resolved from where judge.sh is run), or PATH=FILE: FILE judged as
# that tree path (a staged copy: the working tree is not touched while it is judged)
added=(); sources=()
for f in "${adds[@]}"; do
  if [[ "$f" == *=* ]]; then
    rel=${f%%=*}
    a=$(realpath -e -- "${f#*=}" 2>/dev/null) && [ -f "$a" ] || die "--add: no such file: ${f#*=}"
    case "$rel" in tu/*.cpp|tu/*.c|include/*.h|include/*.hpp|metadata/matching/data-owners.tsv|metadata/matching/opaque-calls.tsv) ;; *) die "--add: $rel is not a unit, header, data ownership table or opaque-call table";; esac
  else
    a=$(realpath -e -- "$f" 2>/dev/null) && [ -f "$a" ] || die "--add: no such file: $f"
    rel=${a#$R/}
    case "$rel" in tu/*|include/*.h|include/*.hpp|metadata/matching/data-owners.tsv|metadata/matching/opaque-calls.tsv) ;; *) die "--add: $f is not a unit, header, data ownership table or opaque-call table of $R";; esac
  fi
  case "/$rel/" in */../*|*/./*) die "--add: $f: not a plain path";; esac
  added+=("$rel"); sources+=("$a")
done
cd "$R"

# remove a run's large outputs, each by name: the tree's files (the commit's listing, the added units, the two links)
# and then its directories, deepest first; the build's images, member lists, resource copies, wpl's blobs (named in
# its link response file) and link files. wpl's per-group work directories (build/link/srcs, objs, tu<n>: names wpl
# chooses) stay.
cleanup() {
  local DA=$1 sha=$2 T=$1/tree B=$1/build L=$1/build/link f n res
  [ "$(dirname "$DA")" = "$R/local/judge" ] && [ -n "$sha" ] || die "cleanup: not a run directory: $DA"
  rm -f -- "$DA/wpl-image"
  if [ -d "$B" ]; then
    [ -f "$L/link.rsp" ] && grep -o 'blob_[0-9a-f]\{8\}\.obj' "$L/link.rsp" | sort -u | sed "s|^|$L/|" | xargs -r rm -f --
    for f in wpl.pe wpl.pe.orig wpl.map wpl.xdb wpl.lib wpl.exp wpl.xex wpl_rdata.cpp wpl_rdata.obj wpl_imports.obj wpl_absolute.obj wpl_slice_absolute.obj \
             probe.pe probe.map probe.log probe.lib probe.exp probe.key probe.xdb probe.rsp link.rsp order.txt layout.env; do
      rm -f -- "$L/$f"
    done
    find "$L" -maxdepth 1 \( -name 'wpl_rdata_*' -o -name 'iltrace-*.xdb' \) -type f -delete 2>/dev/null || true
    rm -f -- "$B/image.pe" "$B/image.xex" "$B/xapilib.members" "$B/xboxkrnl.members" "$B/ordinals.tsv" "$B/imports.txt"
    # (the resource sections image-build.sh copies: the names its RES list gives)
    res=$(sed -n 's/^RES="\(.*\)"$/\1/p' "$T/tools/image-build.sh" 2>/dev/null)
    for n in ${res:-00:x 01:x obstr_qn:x occl_qn:x mix_l360:x radio_qn:x 4D5307E6:x}; do rm -f -- "$B/res/${n%%:*}.bin"; done
    rmdir "$B/res" 2>/dev/null
    [ -d "$L" ] && find "$L" -mindepth 2 -type f -delete 2>/dev/null && find "$L" -mindepth 1 -depth -type d -empty -delete 2>/dev/null
  fi
  [ -d "$DA/native" ] && find "$DA/native" -type f -delete 2>/dev/null && find "$DA/native" -depth -type d -empty -delete 2>/dev/null
  [ -d "$DA/run-cache" ] && find "$DA/run-cache" -type f -delete 2>/dev/null && find "$DA/run-cache" -depth -type d -empty -delete 2>/dev/null
  if [ -d "$T" ]; then
    git ls-tree -r -z --name-only "$sha" | grep -zv '^local/' | sed -z "s|^|$T/|" | xargs -0 -r rm -f --
    [ -f "$DA/added.tsv" ] && cut -f1 "$DA/added.tsv" | sed "s|^|$T/|" | xargs -r rm -f --
    [ -L "$T/local" ] && rm -f -- "$T/local"
    [ -L "$T/tools/rust/debugnames-rs/target" ] && rm -f -- "$T/tools/rust/debugnames-rs/target"
    { git ls-tree -r -d -z --name-only "$sha" | grep -zv '^local\(/\|$\)'
      [ -f "$DA/added.tsv" ] && cut -f1 "$DA/added.tsv" | while read -r p; do p=$(dirname "$p"); while [ "$p" != . ]; do printf '%s\0' "$p"; p=$(dirname "$p"); done; done
    } | sort -zru | sed -z "s|^|$T/|" | xargs -0 -r rmdir --ignore-fail-on-non-empty --
    rmdir "$T" 2>/dev/null || { echo "judge.sh: left in $T (not the commit's files: written by the build?):" >&2; find "$T" -mindepth 1 -not -type d | head -5 >&2; }
  fi
}
if [ -n "$clean" ]; then
  C=$(realpath -e -- "$clean") || exit 2
  [ "$(dirname "$C")" = "$R/local/judge" ] || die "--clean takes a run directory local/judge/<UTC>-<sha12>"
  sha=$(jq -r '.commit // empty' "$C/judge.json" 2>/dev/null)
  [ -n "$sha" ] || sha=$(git rev-parse --verify --quiet "${C##*-}^{commit}") || die "no commit for $C"
  cleanup "$C" "$sha"
  echo "judge.sh: cleaned $C ($(du -sh "$C" | cut -f1) left)"
  exit 0
fi
# old runs out of local/judge, their build files deleted, old cache objects and traces too (tools/disk-prune); detached, so no `wait` here sees it
setsid -f "$R/tools/disk-prune" > /dev/null 2>&1 < /dev/null
sha=$(git rev-parse --verify --quiet "$commit^{commit}") || die "not a commit: $commit"
J=${IMAGEJUDGE_BIN:-$R/local/odin-bin/imagejudge} # (IMAGEJUDGE_BIN: a candidate judge, tried before it is installed)
NATIVE=${JUDGE_LTCG:-$R/local/wpl/ltcg}
COFFSIZES=$R/local/odin-bin/coffsizes
[ -x "$NATIVE" ] && [ -x "$COFFSIZES" ] || die "missing native compiler CLI or coffsizes"
[ -x "$J" ] || die "no $J (odin build tools/odin/imagejudge -out:local/odin-bin/imagejudge -o:speed)"
[ -s "$R/local/bfb/imports.json" ] || die "missing local/bfb/imports.json (run tools/judge-inputs restore; required for native SEH and import stubs)"
WPLBIN=${JUDGE_WPL:-$R/local/wpl/wpl-image} # the one installed wpl (local/wpl/VERSION-image); JUDGE_WPL only for an A/B
[ -x "$WPLBIN" ] || die "no $WPLBIN"
candidate_owners=
if [ -n "${JUDGE_DATA_OWNERS:-}" ]; then
  candidate_owners=$(realpath -e -- "$JUDGE_DATA_OWNERS") || die "no ownership table: $JUDGE_DATA_OWNERS"
  [ -f "$candidate_owners" ] && [ -s "$candidate_owners" ] || die "empty or non-file ownership table: $candidate_owners"
fi
shared_bss=${WPL_SHARED_BSS:-}
# provenance (docs/BOOTSTRAP.md): are the project-made inputs read from local/ the ones committed in
# metadata/judge-inputs/, and are the verdict-affecting tool sources clean? Recorded in judge.json; with
# JUDGE_REQUIRE_CLEAN_TOOLS=1 any problem refuses the run (a verdict that git alone could re-run).
provenance=$("$R/tools/judge-inputs" provenance "$sha") || die "tools/judge-inputs provenance failed"
if [ "${JUDGE_REQUIRE_CLEAN_TOOLS:-0}" = 1 ] && ! jq -e '.clean' <<< "$provenance" > /dev/null; then
  die "JUDGE_REQUIRE_CLEAN_TOOLS=1: $(jq -r '.problems | join("; ")' <<< "$provenance")"
fi
TABLE=metadata/matching/judge-allowances.tsv
if [ -n "$wtables" ]; then
  [ -s "$TABLE" ] || die "no $TABLE in the working tree"
else
  git cat-file -e "$sha:$TABLE" 2>/dev/null || die "$sha has no $TABLE (commit it, or --worktree-tables to judge with the working tree's)"
fi

# 1. the units, checked against the commit before anything is made
if [ -n "$units_arg" ]; then
  units=$({ grep -v -e '^[[:space:]]*#' -e '^[[:space:]]*$' "$units_arg" || true; } | cut -f1)
else
  units=$(git show "$sha:metadata/matching/units.tsv" | tail -n +2 | cut -f1 | grep -v '^$')
fi
declare -A added_set=()
for a in "${added[@]}"; do added_set[$a]=1; done
check_units=()
for u in $units; do
  # (a path outside the tree would build the working tree's file)
  case "$u" in /*|*..*) die "unit paths are relative to the commit's tree: $u";; esac
  [ -n "${added_set[$u]}" ] && continue
  check_units+=("$u")
done
if [ ${#check_units[@]} -gt 0 ]; then
  bad_idx=$(printf "$sha:%s\n" "${check_units[@]}" | git cat-file --batch-check | awk '$2 != "blob" { print NR - 1; exit }')
  [ -z "$bad_idx" ] || die "no unit ${check_units[$bad_idx]} in $sha"
fi

# 2. the directory and the tree
mkdir -p local/judge
D=""
for _t in 1 2 3 4 5 6 7 8; do
  cand=local/judge/$(date -u +%Y%m%dT%H%M%SZ)-${sha:0:12}
  if mkdir "$cand" 2>/dev/null; then D=$cand; break; fi
  sleep 1
done
[ -n "$D" ] || die "could not allocate a unique local/judge/<UTC>-${sha:0:12} directory"
DA=$R/$D
# Pin the installed matcher for this run. An atomic tool upgrade must not
# change either the executable or its recorded digest during an active check.
# Explicit JUDGE_WPL candidates retain their supplied path (including wrappers).
if [ -z "${JUDGE_WPL:-}" ]; then
  cp --reflink=auto -- "$WPLBIN" "$DA/wpl-image" || die "could not snapshot $WPLBIN"
  chmod a-w "$DA/wpl-image" || die "could not protect matcher snapshot"
  WPLBIN=$DA/wpl-image
fi
mkdir "$DA/tree"
git archive "$sha" -- . ':(exclude)local' | tar -x -C "$DA/tree" || die "git archive $sha failed"
ln -s "$R/local" "$DA/tree/local"
mkdir -p "$DA/tree/tools/rust/debugnames-rs"
ln -s "$R/tools/rust/debugnames-rs/target" "$DA/tree/tools/rust/debugnames-rs/target"
started=$(date -u +%FT%TZ)
: > "$DA/added.tsv"
for i in "${!added[@]}"; do
  rel=${added[$i]}
  mkdir -p "$(dirname "$DA/tree/$rel")"
  cp -- "${sources[$i]}" "$DA/tree/$rel"
  printf '%s\t%s\n' "$rel" "$(sha256sum < "$DA/tree/$rel" | cut -c1-64)" >> "$DA/added.tsv"
done
{ printf '%s\n' $units; for rel in "${added[@]}"; do [[ "$rel" == tu/* ]] || continue; printf '%s\n' $units | grep -qxF -- "$rel" || echo "$rel"; done; } | grep -v '^$' > "$DA/units.txt"
# the tables the judge reads
mkdir "$DA/tables"
if [ -n "$wtables" ]; then
  cp -- "$TABLE" metadata/matching/data-owners.tsv "$DA/tables/"
  cp -- "$DA/tables/data-owners.tsv" "$DA/tree/metadata/matching/data-owners.tsv"
  [ -f metadata/matching/native.tsv ] && cp -- metadata/matching/native.tsv "$DA/tree/metadata/matching/native.tsv"
  tables_from="working tree (not the commit's)"
else
  cp -- "$DA/tree/$TABLE" "$DA/tree/metadata/matching/data-owners.tsv" "$DA/tables/"
  tables_from=commit
fi
if [ -n "$candidate_owners" ]; then
  cp -- "$candidate_owners" "$DA/tables/data-owners.tsv" || die "could not snapshot ownership table: $candidate_owners"
  cp -- "$DA/tables/data-owners.tsv" "$DA/tree/metadata/matching/data-owners.tsv" || die "could not stage ownership table"
  tables_from="$tables_from; candidate data-owners.tsv ($candidate_owners)"
fi
# absolute includes: a quoted #include naming a file outside the tree is read from wherever it is; one in this
# checkout must be the commit's own file, else the build is not the commit's
abs="$DA/absolute-includes.tsv"; : > "$abs"
mapfile -t inc_dirs < <(jq -r '.include[]? // empty' "$DA/tree/bfb.json")
pending=(); while read -r u; do pending+=("$DA/tree/$u"); done < "$DA/units.txt"
for rel in "${added[@]}"; do [[ "$rel" == include/* ]] && pending+=("$DA/tree/$rel"); done
declare -A seen=()
while [ ${#pending[@]} -gt 0 ]; do
  wave=()
  for f in "${pending[@]}"; do
    [ -n "${seen[$f]}" ] && continue
    seen[$f]=1
    wave+=("$f")
  done
  pending=()
  [ ${#wave[@]} -gt 0 ] || break
  while IFS=$'\t' read -r f inc; do
    p=""
    case "$inc" in
      /*) p=$inc ;;
      *)
        if [ -f "${f%/*}/$inc" ]; then
          p="${f%/*}/$inc"
        else
          for idir in "${inc_dirs[@]}"; do
            if [ -f "$DA/tree/$idir/$inc" ]; then
              p="$DA/tree/$idir/$inc"
              break
            fi
          done
        fi
        ;;
    esac
    [ -n "$p" ] && [ -f "$p" ] || continue
    pending+=("$p")
    [[ "$inc" == /* ]] || continue
    if [[ "$p" == "$R/"* && "$p" != "$DA/"* ]]; then
      rel=${p#$R/}
      if git cat-file -e "$sha:$rel" 2>/dev/null && cmp -s "$p" <(git show "$sha:$rel"); then
        printf '%s\t%s\t%s\n' "${f#$DA/tree/}" "$p" same-as-commit >> "$abs"
      else
        die "${f#$DA/tree/} includes $p, which is not the commit's ($rel): the build would not be $sha's"
      fi
    else
      printf '%s\t%s\t%s\n' "${f#$DA/tree/}" "$p" "outside-the-checkout:$(sha256sum < "$p" | cut -c1-64)" >> "$abs"
    fi
  done < <(awk '
    match($0, /^[[:space:]]*#[[:space:]]*include[[:space:]]*"[^"]+"/) {
      s = substr($0, RSTART, RLENGTH)
      sub(/^[^"]*"/, "", s)
      sub(/"$/, "", s)
      print FILENAME "\t" s
    }
  ' "${wave[@]}")
done

# the sha256 of everything outside the commit that makes the verdict, before the build and again after it
h() { [ -e "$1" ] && sha256sum < "$1" | cut -c1-64 || echo missing; }
hdir() { [ -d "$1" ] && (cd "$1" && find -L . -type f -print0 | LC_ALL=C sort -z | xargs -0 sha256sum) | sha256sum | cut -c1-64 || echo missing; }
inputs() {
  local args=(--arg commit "$sha" --arg wpl-image "$(h "$WPLBIN")" --arg imagejudge "$(h "$J")"
    --arg ltcg-native "$(h "$NATIVE")" --arg coffsizes "$(h "$COFFSIZES")"
    --arg data-sizes.tsv "$(h "$DA/tables/data-sizes.tsv")"
    --arg split-bss "${WPL_SPLIT_BSS:-0}" --arg shared-bss "${WPL_SHARED_BSS:-}" --arg sparse-bss "${WPL_SHARED_BSS_GAPS:-0}" --arg sparse-padding "${WPL_SHARED_BSS_PADDING:-}" --arg sparse-escape "${WPL_SHARED_BSS_ESCAPE:-}"
    --arg retail-pe "$(h local/reference/default.pe)"
    --arg fastlink-link.exe "$(h local/xdk-fastlink/link.exe)" --arg fastlink-mspdb80.dll "$(h local/xdk-fastlink/mspdb80.dll)"
    --arg stock-link.exe "$(h local/xdk/XDK/bin/win32/link.exe)" --arg imagexex.exe "$(h local/xdk/XDK/bin/win32/imagexex.exe)"
    --arg debugnames-rs "$(h tools/rust/debugnames-rs/target/release/debugnames-rs)"
    --arg xapilib.lib "$(h local/xdk/XDK/lib/xbox/xapilib.lib)" --arg xboxkrnl.lib "$(h local/xdk/XDK/lib/xbox/xboxkrnl.lib)"
    --arg prelude/ghidra.h "$(h local/bfb/auto/prelude/ghidra.h)" --arg names.json "$(h local/bfb/names.json)"
    --arg imports.json "$(h local/bfb/imports.json)" --arg extents.json "$(h local/bfb/extents.json)" --arg retail-names.tsv "$(h local/debugnames/retail-names.tsv)"
    --arg judge-allowances.tsv "$(h "$DA/tables/judge-allowances.tsv")" --arg data-owners.tsv "$(h "$DA/tables/data-owners.tsv")"
    --arg include/xdk-xbox "$(hdir local/xdk/XDK/include/xbox)" --arg include/test-stub "$(hdir local/test/stub)")
  [ -z "$shared_bss" ] || args+=(--arg WPL_SHARED_BSS "$shared_bss")
  local label path f
  while IFS=$'\t' read -r label path; do
    for f in cl.exe c1.dll c1xx.dll c2.dll; do args+=(--arg "compiler/$label/$f" "$(h "$(dirname "$path")/$f")"); done
  done < <(jq -r '.compilers | to_entries[] | [.key, .value] | @tsv' "$DA/tree/bfb.json")
  jq -n "${args[@]}" '$ARGS.named'
}
inputs > "$DA/inputs.json"

# 3. the build, from the tree, in a fixed environment (image-build.sh takes the judge's own slot, IMAGE_SLOT=judge)
# Retired units stay in units.txt for imagejudge's membership/data validation,
# but have no source to compile. imagejudge rejects any code in a 'none' unit.
# Filter here as well as in image-build.sh so older commits can be judged with
# an ownership-migration candidate without changing their build script.
build_units=()
while IFS= read -r u; do
  if head -n 5 "$DA/tree/$u" | grep -qE '^[[:space:]]*//.*from the records[[:space:]]+none[[:space:]]*$'; then
    continue
  fi
  build_units+=("$u")
done < "$DA/units.txt"
cp -- "$DA/tree/bfb.json" "$DA/bfb.json.orig"
jq --arg r "$R/" '.compilers |= map_values($r + .)' "$DA/bfb.json.orig" > "$DA/tree/bfb.json"
( cd "$DA/tree" && timeout "${JUDGE_BUILD_TIMEOUT:-1200}" "$R/tools/capped.sh" 16G env -i PATH=/usr/bin:/bin HOME="$HOME" LANG=C.UTF-8 \
    XDG_RUNTIME_DIR="${XDG_RUNTIME_DIR:-/run/user/$(id -u)}" USE_WINE="${USE_WINE:-0}" LTCG_NO_CACHE=${JUDGE_NO_CACHE:-1} LTCG_RUN_CACHE="$DA/run-cache" LTCG_JOBS=${JUDGE_JOBS:-8} WPL_LAYOUT_TRIES=${WPL_LAYOUT_TRIES:-1} WPL_SHARED_BSS="$shared_bss" WPL_SPLIT_BSS="${WPL_SPLIT_BSS:-0}" WPL_SHARED_BSS_GAPS="${WPL_SHARED_BSS_GAPS:-0}" WPL_SHARED_BSS_PADDING="${WPL_SHARED_BSS_PADDING:-}" WPL_SHARED_BSS_ESCAPE="${WPL_SHARED_BSS_ESCAPE:-}" WPL="$WPLBIN" IMAGE_SLOT=${JUDGE_SLOT-judge} \
    ./tools/image-build.sh ../build "${build_units[@]}" ) > "$DA/build.log" 2>&1
build_exit=$?
for f in build/image.pe build/link/wpl.pe build/link/wpl.map; do
  [ -s "$DA/$f" ] || { mv -f "$DA/bfb.json.orig" "$DA/tree/bfb.json" 2>/dev/null; echo "judge.sh: the build made no $f (exit $build_exit); $D/build.log:" >&2; tail -5 "$DA/build.log" >&2; [ -n "$keep" ] || cleanup "$DA" "$sha"; exit 2; }
done

# Native compiler sizes: select exactly the units owning map datums, then compile from the archived tree.
"$J" --root "$DA/tree" --data-units "$DA/data-units.txt" "$R/local/reference/default.pe" "$DA/build/image.pe" \
  "$DA/build/link/wpl.pe" "$DA/build/link/wpl.map" "$DA/units.txt" > "$DA/data-units.log" 2>&1 || { mv -f "$DA/bfb.json.orig" "$DA/tree/bfb.json" 2>/dev/null; die "data-unit discovery failed ($D/data-units.log)"; }
( cd "$DA/tree" && "$R/tools/capped.sh" 16G env -i PATH=/usr/bin:/bin HOME="$HOME" LANG=C.UTF-8 \
    XDG_RUNTIME_DIR="${XDG_RUNTIME_DIR:-/run/user/$(id -u)}" USE_WINE="${USE_WINE:-0}" LTCG_NO_CACHE=${JUDGE_NO_CACHE:-1} LTCG_RUN_CACHE="$DA/run-cache" LTCG_JOBS=${JUDGE_JOBS:-8} WPL="$WPLBIN" IMAGE_SLOT=${JUDGE_SLOT:-judge} \
    "$NATIVE" native-objects "$DA/data-units.txt" "$DA/native" "$DA/objects.txt" ) > "$DA/native.log" 2>&1 || { mv -f "$DA/bfb.json.orig" "$DA/tree/bfb.json" 2>/dev/null; die "native compilation failed ($D/native.log)"; }
mv -f "$DA/bfb.json.orig" "$DA/tree/bfb.json"
"$COFFSIZES" "$DA/objects.txt" "$DA/tables/data-sizes.tsv" > "$DA/sizes.log" 2>&1 || die "COFF sizes failed ($D/sizes.log)"
# This generated input first exists after the build; freeze its hash before the contents comparison.
jq --arg hash "$(h "$DA/tables/data-sizes.tsv")" '."data-sizes.tsv" = $hash' "$DA/inputs.json" > "$DA/inputs-sized.json"
mv "$DA/inputs-sized.json" "$DA/inputs.json"

# 4. the judge
"$J" --root "$DA/tree" --allowances "$DA/tables/judge-allowances.tsv" --data-owners "$DA/tables/data-owners.tsv" \
  --data-sizes "$DA/tables/data-sizes.tsv" --json "$DA/verdict.json" "$R/local/reference/default.pe" "$DA/build/image.pe" \
  "$DA/build/link/wpl.pe" "$DA/build/link/wpl.map" "$DA/units.txt" > "$DA/judge.txt" 2>&1
rc=$?
cat "$DA/judge.txt"
[ $rc -le 1 ] && [ -s "$DA/verdict.json" ] || { echo "judge.sh: imagejudge failed (exit $rc)" >&2; [ -n "$keep" ] || cleanup "$DA" "$sha"; exit 2; }
inputs > "$DA/inputs-after.json"
if ! cmp -s "$DA/inputs.json" "$DA/inputs-after.json"; then
  echo "judge.sh: inputs changed during the build (the verdict is not reproducible):" >&2
  diff <(jq -S . "$DA/inputs.json") <(jq -S . "$DA/inputs-after.json") | grep '^[<>]' >&2
  rc=2
fi

# 5. judge.json: the verdict with the hashes of everything that made it
pa_count=0
[ -f "$DA/build/placed-alternates.tsv" ] && pa_count=$(awk 'NR > 1 && /^0x/ { c++ } END { print c+0 }' "$DA/build/placed-alternates.tsv")
# (the call sites metadata/matching/opaque-calls.tsv kept opaque: wpl writes build/opaque-call-sites.tsv when there is a table)
oc_count=0
[ -f "$DA/build/opaque-call-sites.tsv" ] && oc_count=$(awk -F"\t" 'NR > 1 { c += $5 } END { print c+0 }' "$DA/build/opaque-call-sites.tsv")
jq -n --arg dir "$D" --arg started "$started" --arg finished "$(date -u +%FT%TZ)" --arg commit "$sha" \
  --arg tables "$tables_from" --argjson build_exit "$build_exit" --argjson placed_alternates "$pa_count" --argjson opaque_calls "$oc_count" --rawfile units "$DA/units.txt" \
  --rawfile added "$DA/added.tsv" --rawfile absolute "$abs" \
  --slurpfile inputs "$DA/inputs.json" --slurpfile after "$DA/inputs-after.json" --slurpfile verdict "$DA/verdict.json" \
  --argjson provenance "$provenance" \
  '{judge: {dir: $dir, started: $started, finished: $finished}, commit: $commit, verdict: $verdict[0].verdict,
    placed_alternates: $placed_alternates, opaque_calls: $opaque_calls,
    units: ($units | split("\n") | map(select(length > 0))),
    added: ($added | split("\n") | map(select(length > 0) | split("\t") | {path: .[0], sha256: .[1]})),
    tables: $tables, build_exit: $build_exit,
    absolute_includes: ($absolute | split("\n") | map(select(length > 0) | split("\t") | {unit: .[0], path: .[1], status: .[2]})),
    inputs: $inputs[0], inputs_unchanged_by_the_build: ($inputs[0] == $after[0]), provenance: $provenance,
    result: $verdict[0]}' > "$DA/judge.json"

# 6. the large outputs go
[ -n "$keep" ] || cleanup "$DA" "$sha"
echo "judge.sh: $D/judge.json"
exit $rc
