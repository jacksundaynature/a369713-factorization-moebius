import json, subprocess
vals={tuple(json.loads(l)['shape']):json.loads(l)['M'] for f in ['clean_M.jsonl','pool_M.jsonl'] for l in open(f)}
bad=0; n=0
for lam,M in sorted(vals.items(), key=lambda t:sum(t[0])):
    if sum(lam)>13 or len(lam)<2: continue
    c=int(subprocess.run(['./corecpp']+[str(x) for x in lam],capture_output=True,text=True,timeout=600).stdout)
    n+=1
    if c!=M: bad+=1; print('MISMATCH',lam,M,c)
print('cpp vs python: checked',n,'mismatches',bad)
