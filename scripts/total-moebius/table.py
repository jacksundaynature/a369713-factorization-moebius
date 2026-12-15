import json
from analyze import E
from partitions import partitions
vals={}
for f in ['clean_M.jsonl','pool_M.jsonl']:
    for l in open(f):
        r=json.loads(l); vals[tuple(r['shape'])]=r['M']
lines=[]; wrong=[]; missing=[]
for n in range(4,17):
    for lam in partitions(n):
        if min(lam)<2 or len(lam)<2: continue
        if lam not in vals: missing.append(lam); continue
        M=vals[lam]; e=E(lam); D=M-e
        sg = 'ok' if M*(-1)**(n-1)>0 else ('0' if M==0 else 'WRONG')
        if sg!='ok': wrong.append((lam,M))
        lines.append(f"| {n} | {','.join(map(str,lam))} | {M} | {e} | {D} | {M/e:.4f} | {sg} |")
open('table.md','w').write("| n | λ | M(λ) | E(λ) | D=M−E | M/E | 符号 |\n|---:|---|---:|---:|---:|---:|---|\n"+"\n".join(lines)+"\n")
print('rows',len(lines),'missing',missing); print('wrong sign',wrong)
