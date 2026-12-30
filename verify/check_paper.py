"""Compare both manuscripts to the computed data, after exact CSV comparisons."""
from pathlib import Path
import ast
import csv
import re

if not __debug__:
    raise RuntimeError("Enable assertions")
paper = Path('PAPER_L2CHI3_RECORD')
tex = paper.with_suffix('.tex').read_text()
md = paper.with_suffix('.md').read_text()
assert tex.count(r'\section{') == 7
assert md.count('\n## ') == 8
assert len(re.findall(r'\\bibitem\{ref\d\}',tex)) == 7
stack = []
for kind, name in re.findall(r'\\(begin|end)\{([^}]+)\}', tex):
    if kind == 'begin':
        stack.append(name)
    else:
        assert stack.pop() == name
assert not stack
depth = 0
for brace in re.findall(r'(?<!\\)[{}]', tex):
    depth += (1 if brace == '{' else -1)
    assert depth >= 0
assert depth == 0
displays = re.findall(r'\\\[(.*?)\\\]', tex, re.S)
assert displays == re.findall(r'\$\$(.*?)\$\$',md,re.S)
assert re.findall(r'\\tag\{(\d+)\}', tex) == list(map(str,range(1,11)))
for doc in [tex,md]:
    assert 'Theorem 1.2(i)' in doc and 'Theorem 1.1(i)' not in doc
    for token in ('2612.00901v1','2612.01200v1','2612.00151','2610.00401','2408.15403','2510.04156',
                  '10.199960638226','10.223164412430','2198.87046848','154.224','1136.396856','111.35',
                  r'B_{2g-1-r}+\sigma B_{2g-r}=\sigma(B_r+\sigma B_{r+1})'):
        assert token in doc, token
for line in Path('witness.out').read_text().splitlines():
    if line.startswith('83 '):
        _,sign,coeff = line.split(' ',2)
        coeff = ast.literal_eval(coeff)
        for i in (0,9,18):
            assert '\n'+(sign if not i else '')+'&'+'&'.join(map(str,coeff[i:i+9])) in tex
    if line.startswith('PASS witness'):
        assert line.split('cycles [')[1][:-1].replace(' ','') in tex
for size in (28,20):
    out = Path(f'cert{size}.out').read_text().splitlines()[0].split()
    assert '&'.join([str(size),out[1].split('=')[1]]+out[3:]) in tex
rows = list(csv.DictReader(open('rows')))
def cells(row, full=False):
    keys = ('n','b','q','g','h') if full else ('n',)
    return '&'.join([row[k] for k in keys+('degree','v2','v3')]+['+' if row['sign']=='1' else '-'])
for i in range(19):
    right = cells(rows[i+19]) if i < 18 else '&&&&'
    assert '\n'+cells(rows[i])+'&'+right in tex
for row in rows[37:]:
    assert '\n'+cells(row,True) in tex
primes = list(csv.DictReader(open('primes')))
for n,b in [('28','5'),('20','4')]:
    base = [r for r in primes if (r['n'],r['b'])==(n,b)]
    assert len(base)==95 and all(int(r['valuation'])>=0 for r in base[12:])
    for key in ('valuation','budget'):
        assert '&'+'&'.join(str(abs(int(r[key]))) for r in base[:12]) in tex
print(f"PASS paper data, {len(displays)} matching displays, 81 witness coefficients and 44 finite rows")
