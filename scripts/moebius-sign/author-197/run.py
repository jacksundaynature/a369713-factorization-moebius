import subprocess,json,sys,time
from pathlib import Path

def shapes(n,hi=None):
 if n==0:yield ();return
 for a in range(min(n,hi or n),1,-1):
  for t in shapes(n-a,a):yield (a,)+t
mode=sys.argv[1]
if mode=='cores': selected=[s for n in range(2,13) for s in shapes(n)]
elif mode=='13': selected=[s for s in shapes(13)]
elif mode=='14': selected=[s for s in shapes(14) if len(s)<=5]
elif mode=='15': selected=[s for s in shapes(15) if len(s)<=4]
elif mode=='one': selected=[(n,) for n in range(13,31)]
elif mode=='two': selected=[(n-b,b) for n in range(13,21) for b in range(2,n//2+1)]
else:selected=[tuple(map(int,s.split(','))) for s in sys.argv[1:]]
for s in selected:
 key='_'.join(map(str,s));dest=Path('audit_'+key+'.json')
 if dest.exists():continue
 result=subprocess.run(['./audit',','.join(map(str,s)),str(dest)],capture_output=True,text=True,timeout=1150)
 print(result.stderr,flush=True)
 if result.returncode:print('FAIL',s,result.returncode,flush=True)
