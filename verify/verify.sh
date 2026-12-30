#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
mkdir -p replay
export TMPDIR="$PWD/replay" CLANG_MODULE_CACHE_PATH="$PWD/replay/cache"
compiler=${CXX:-c++}
run_gp(){
  gp -fq -s 1G "$1.gp" </dev/null >"$TMPDIR/$1.out" 2>&1
  if grep -F '***' "$TMPDIR/$1.out"; then exit 1; fi
}
"$compiler" -O3 -std=c++17 -Wall -Wextra -Werror tight.cpp -o replay/check
replay/check <trial.txt >replay/tight.out
cat replay/tight.out
python3 -B close.py replay/tight.out
for i in independent proof; do run_gp "$i"; done
grep '^PASS independent 257 product degree 201 normalized gcds 1 1' replay/independent.out
test "$(grep -c '^PASS 95 primes' replay/proof.out)" = 4
grep '^WITNESS 257 degrees \[67, 67, 67\]' replay/proof.out
grep '^monic gcds 1 1 roots 0' replay/proof.out
grep '^ARITHMETIC COMPLETE' replay/proof.out
cd baseline
for n in 28 20; do
 "$compiler" -std=c++17 -O2 -Wall -Wextra -Werror "cert${n}_portable.cpp" -o "$TMPDIR/cert$n"
 "$TMPDIR/cert$n" <"trial$n.txt" >"cert$n.out"
 cat "cert$n.out"
done
python3 -I arithmetic.py
run_gp witness
cmp witness.expected "$TMPDIR/witness.out"
echo 'Verification passed'
