#!/usr/bin/env bash
# tools/tests/clean-clone.sh: verify that a fresh clone of HEAD builds retail cleanly.
#
#   1. git clone of this repository's HEAD into DEST/repo (committed files only)
#   2. DEST/repo/local/ gets links to the proprietary inputs: reference/default.pe,
#      every xdk* directory, every wine* prefix (docs/BOOTSTRAP.md)
#   3. tools/bootstrap in the clone (restores judge inputs, builds judge tools from the commit)
#   4. tools/judge.sh in the clone: cold judge of HEAD
# Exit 0 only when the judge says PASS and its provenance is clean. Takes about 6 minutes.
#
# usage: tools/tests/clean-clone.sh [INPUTS [DEST]]
#   INPUTS  a directory laid out like local/ holding the proprietary inputs (default: this checkout's local/)
#   DEST    a directory that does not exist yet (default: tmp/work/clean-clone/<UTC>)
set -uo pipefail
M=$(cd "$(dirname "$0")/../.." && pwd -P)
I=$(cd "${1:-$M/local}" && pwd -P) || { echo "clean-clone: no such inputs directory" >&2; exit 2; }
D=${2:-$M/tmp/work/clean-clone/$(date -u +%Y%m%dT%H%M%SZ)}
[ ! -e "$D" ] || { echo "clean-clone: $D exists; name a new directory" >&2; exit 2; }
mkdir -p "$D" && D=$(cd "$D" && pwd -P)
R=$D/repo
step() { echo; echo "=== $* ($(date -u +%T))"; }
fail() { echo "clean-clone: FAILED at: $*"; exit 1; }

step "clone HEAD"
git clone -q "$M" "$R" || fail "git clone"
cd "$R" || fail "cd"
git log --oneline -1 | cut -c1-80

step "local/: the proprietary inputs, linked from $I"
mkdir -p local/reference
[ -e "$I/reference/default.pe" ] && ln -s "$I/reference/default.pe" "local/reference/default.pe"
for x in "$I"/xdk "$I"/xdk-[0-9]* "$I"/wine "$I"/wine.shard0; do
  [ -e "$x" ] && ln -s "$x" "local/$(basename "$x")"
done
ls local local/reference | tr '\n' ' '; echo

step "tools/bootstrap"
tools/bootstrap > "$D/bootstrap.log" 2>&1 || { tail -15 "$D/bootstrap.log"; fail "tools/bootstrap (log: $D/bootstrap.log)"; }
tail -8 "$D/bootstrap.log"

step "cold judge of HEAD"
t0=$(date +%s)
JUDGE_SLOT=cleanclone JUDGE_REQUIRE_CLEAN_TOOLS=1 tools/judge.sh > "$D/judge.log" 2>&1; rc=$?
echo "judge exit $rc, $(( $(date +%s) - t0 )) s"
head -1 "$D/judge.log" | cut -c1-200
tail -2 "$D/judge.log" | cut -c1-200
[ "$rc" = 0 ] || fail "the judge (log: $D/judge.log)"

echo
echo "clean-clone: PASS. A clone of $(git rev-parse --short HEAD) builds retail."
