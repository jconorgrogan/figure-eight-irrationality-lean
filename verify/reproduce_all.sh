#!/bin/sh
# No network access or in-tree build dependencies.
set -eu
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
cd "$(dirname "$0")"
src=$PWD
work=$(mktemp -d "$src/.replay.XXXXXXXX")
trap 'cd "$src"; rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
cp energy.hpp cert28_portable.cpp cert20_portable.cpp trial28.txt trial20.txt \
   arithmetic.py core.gp witness.gp finite.gp period.gp digits.gp modular.gp \
   digits.expected witness.expected finite.csv primes.csv "$work/"
paper=PAPER_L2CHI3_RECORD
paper_dir=$src
if ! test -f "$paper_dir/$paper.tex"; then
    if test -f "$src/../paper/$paper.tex"; then
        paper_dir=$src/../paper
    else
        paper_dir=$src/..
    fi
fi
cp check_paper.py "$paper_dir/$paper.tex" "$work/"
if test -f "$paper.md"; then cp "$paper.md" "$work/"; else cp "$paper_dir/$paper.md" "$work/"; fi
cd "$work"
export TMPDIR="$work" CLANG_MODULE_CACHE_PATH="$work/cache"
compiler=${CXX:-c++}
"$compiler" --version | head -1
gp --version 2>&1 | head -1
python3 --version
for n in 28 20; do
    echo "Building cert${n}_portable.cpp -std=c++17 -O2 -Wall -Wextra -Werror"
    if ! "$compiler" -std=c++17 -O2 -Wall -Wextra -Werror "cert${n}_portable.cpp" -o "cert$n" >build.log 2>&1 || test -s build.log; then
        cat build.log >&2
        exit 1
    fi
    "./cert$n" <"trial$n.txt" >"cert$n.out"
    cat "cert$n.out"
done
python3 -I arithmetic.py
for job in witness digits period finite; do
    if ! gp -fq -s 1G "$job.gp" </dev/null >"$job.out" 2>&1 || grep -Fq '***' "$job.out"; then
        tail -50 "$job.out" >&2
        exit 1
    fi
    case "$job" in
      witness|digits)
        cmp "$job.expected" "$job.out"
        cat "$job.out" ;;
      period)
        test "$(grep -c '25 entries worst error' period.out)" = 2
        cat period.out ;;
      finite)
        test "$(tail -1 finite.out)" = 'PASS finite'
        test "$(grep -c '^row,' finite.out)" = 44
        test "$(grep -c '^prime,' finite.out)" = 4180
        { echo n,b,q,g,h,degree,v2,v3,sign,count; sed -n 's/^row,//p' finite.out; } > rows
        { echo n,b,q,g,h,p,valuation,budget,rank; sed -n 's/^prime,//p' finite.out; } > primes
        cmp finite.csv rows
        cmp primes.csv primes
        echo 'PASS 37 row counts x 95 primes + 7 additional designs x 95 primes'
        echo 'PASS 4180 valuations, 0 violations, 44 exact signs' ;;
    esac
    echo "PASS $job"
done
python3 -I check_paper.py
if command -v pdflatex >/dev/null 2>&1; then
    for pass in 1 2; do
        pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error "$paper.tex" >tex.out || { tail -40 tex.out; exit 1; }
    done
    test -s "$paper.pdf"
    if grep -E 'undefined references|undefined citations|LaTeX Error' "$paper.log"; then exit 1; fi
    echo "PASS pdflatex (two passes)"
elif test -n "${TECTONIC_LOCAL_BUNDLE:-}"; then
    test -d "$TECTONIC_LOCAL_BUNDLE"
    tectonic --only-cached -b "$TECTONIC_LOCAL_BUNDLE" --keep-logs "$paper.tex"
    test -s "$paper.pdf"
    if grep -E 'LaTeX Warning|Overfull|Underfull|Missing character' "$paper.log"; then exit 1; fi
    echo "PASS Tectonic (local bundle)"
else
    echo 'PASS structural TeX checks (no local TeX engine selected)'
fi
echo '100% PASS'
