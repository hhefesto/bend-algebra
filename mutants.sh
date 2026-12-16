#!/usr/bin/env bash
# ./mutants.sh: this library's laws must refuse each mistake in its
# probe/mutants/: every patch there breaks the library on purpose, one
# mistake at a time (patch -p1 from here), and the kernel (--verdict) must
# refuse a module of the broken copy. The patches run at once, one per
# core (bend on PATH); the copies are made in a temporary directory and
# removed.
set -eu
command -v bend > /dev/null || { echo "bend is not on PATH"; exit 2; }
here=$(cd "$(dirname "$0")" && pwd)
modules="Ring Vec Order Matrix Block Semiring Solver"
t=$(mktemp -d)
one() {
  p=$1 n=$(basename "$1" .patch) w="$t/$(basename "$1" .patch)"
  mkdir "$w"; cp "$here"/*.bend "$w/"
  if ! (cd "$w" && patch -s -p1 < "$p"); then echo "$n: the patch no longer applies"; return; fi
  for m in $modules; do
    if (cd "$w" && bend "$m.bend" --verdict 2>&1) | grep -q 'SOME PROOFS FAIL'; then
      echo "$n: caught ($m.bend)"; return
    fi
  done
  echo "$n: NOT CAUGHT"
}
for p in "$here"/probe/mutants/*.patch; do one "$p" > "$t/$(basename "$p" .patch).out" & done
wait
cat "$t"/*.out | tee "$t/all"
bad=0; grep -q -v ': caught (' "$t/all" && bad=1
rm -rf "$t"
exit $bad
