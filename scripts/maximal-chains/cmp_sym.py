import json,sys
from core_sym import ShapeSym
ref={tuple(r['lam']):r for r in map(json.loads,open('data_Z.jsonl'))}
bad=0;cnt=0
for lam,r in ref.items():
    if sum(lam)>int(sys.argv[1]): continue
    S=ShapeSym(lam); C=S.C(S.bottom); b=list(S.chain_counts())
    cnt+=1
    if C!=r['C'] or b!=r['b']: bad+=1; print("MISMATCH",lam)
print(cnt,"shapes, mismatches",bad)
