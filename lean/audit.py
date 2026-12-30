"""Regenerate the theorem inventory or verify a saved Lean audit."""
from pathlib import Path
import re
import sys
from collections import Counter

files = sorted(p for p in Path('.').glob('*.lean') if p.stem != 'AxiomAudit')
names, sections = [], []
total = 0
for path in files:
    lines = path.read_text().splitlines()
    local = []
    ns = ''
    for line in lines:
        if m := re.match(r'^namespace (\S+)', line):
            ns = m[1]
        if m := re.match(r'^theorem (\S+)', line):
            local.append(ns + '.' + m[1])
    names.extend(local)
    total += len(lines)
    sections.append(f'## [{path}]({path})\n\n{len(lines):,} lines, {len(local)} theorems\n\n'
                    + ''.join(f'- `{name}`\n' for name in local))
audit = 'import L2Chi3\n\n' + ''.join(f'#print axioms {n}\n' for n in names)
checks = len(names)
total += checks + 2
sections.append(f'## [AxiomAudit.lean](AxiomAudit.lean)\n\n{checks+2} lines, {checks} checks\n')
inventory = (f'# Kernel audit inventory\n\n{len(files)+1} Lean files, {total:,} lines, '
             f'{checks} named theorems. See [the audit output](axioms.txt).\n\n'
             + '\n'.join(sections))
if sys.argv[1:] == ['--check']:
    if Path('AxiomAudit.lean').read_text() != audit or Path('THEOREMS.md').read_text() != inventory:
        sys.exit('Stale inventory')
    kinds = ['does not depend on any axioms', 'depends on axioms: [propext]',
             'depends on axioms: [propext, Classical.choice, Quot.sound]']
    lines = Path('axioms.txt').read_text().splitlines()
    if len(lines) != checks or len(set(names)) != checks:
        sys.exit('Incorrect audit count')
    counts = Counter()
    for name, line in zip(names, lines):
        if line not in [f"\'{name}\' {kind}" for kind in kinds]:
            sys.exit(f'Unexpected result for {name} — {line}')
        counts[line.split("' ", 1)[1]] += 1
    for kind in kinds:
        print(counts[kind], kind)
else:
    Path('AxiomAudit.lean').write_text(audit)
    Path('THEOREMS.md').write_text(inventory)
print(total, 'lines,', checks, 'theorems')
