import subprocess,json,itertools,math
out={}
for n in range(31,46):
 found=False;tries=0
 for values in itertools.combinations(range(1,7),3):
  if found:break
  for mult in itertools.product(range(1,12),repeat=3):
   if not 8<=sum(mult)<=15 or sum(a*b for a,b in zip(values,mult))!=n:continue
   W=[v for v,m in zip(values,mult) for _ in range(m)];tries+=1
   r=subprocess.run(['./upper','w:'+','.join(map(str,W)),'scalar_temp.json'],capture_output=True,text=True,timeout=60)
   if r.returncode:print('ERROR',n,r.stderr,flush=True);continue
   d=json.load(open('scalar_temp.json'));mu=d['root_mu']
   if mu*(-1)**(len(W)-1)<0:
    out[n]={'u':W,'mu':mu,'rank':len(W)-1,'N':d['N'],'tries':tries};found=True;print(n,out[n],flush=True);break
 if not found:print('MISSING',n,tries,flush=True)
 with open('scalar_witnesses.json','w') as f:json.dump(out,f,indent=2)
