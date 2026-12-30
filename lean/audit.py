"""Emit an explicit #print axioms command for every named project theorem."""
from pathlib import Path
import re
files=sorted(p for p in Path('.').glob('*.lean') if p.stem not in {'AxiomAudit'})
audit=['import L2Chi3','']
manifest=[]
for p in files:
    ns=''
    names=[]
    lines=p.read_text().splitlines()
    for line in lines:
        m=re.match(r'^namespace (\S+)',line)
        if m: ns=m[1]
        m=re.match(r'^theorem (\S+)',line)
        if m:
            name=ns+'.'+m[1]
            audit.append('#print axioms '+name)
            names.append(name)
    manifest.append((p.name,len(lines),names))
Path('AxiomAudit.lean').write_text('\n'.join(audit)+'\n')
Path('THEOREMS.md').write_text('# Kernel audit inventory\n\n'+
  ''.join('## '+p+'\n\n'+str(n)+' lines, '+str(len(names))+' theorems\n\n'+
  ''.join('- `'+name+'`\n' for name in names)+'\n' for p,n,names in manifest)
  +f'## AxiomAudit.lean\n\n{len(audit)} lines, {len(audit)-2} checks\n')
print(len(audit)-2, 'theorems')
