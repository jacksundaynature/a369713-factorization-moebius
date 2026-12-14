import json, pathlib, subprocess, sys, time

ROOT=pathlib.Path(__file__).resolve().parent
def cores(n, cap=None):
    if n==0:
        yield ()
    for a in range(min(n,cap or n),1,-1):
        for tail in cores(n-a,a):
            yield (a,)+tail

def run(shape,mode='all'):
    stem=mode+'_'+'_'.join(map(str,shape))
    dest=ROOT/(stem+'.json')
    if dest.exists(): return json.loads(dest.read_text())
    start=time.monotonic()
    with (ROOT/(stem+'.log')).open('w') as log:
        subprocess.run([str(ROOT/'check'),mode,str(dest),*map(str,shape)],stdout=log,stderr=log,check=True,timeout=1100,cwd=ROOT)
    row=json.loads(dest.read_text())
    print(shape,mode,row['elements'],row['pairs'],row['badA'],row['badB'],row['badC'],round(time.monotonic()-start,3),flush=True)
    return row

if __name__=='__main__':
    task=sys.argv[1]
    if task=='cores':
        for n in range(2,int(sys.argv[2])+1):
            for sh in cores(n):run(sh)
    elif task=='one':
        for n in range(1,31):run((n,))
    elif task=='two':
        for n in range(4,21):
            for b in range(2,n//2+1):run((n-b,b))
        run((16,5))
    elif task=='maxima':
        for sh in [(11,4),(5,4,4),(7,2,2,2),(6,4,2,2),(5,4,3,2),(4,4,4,2),(12,4),(5,4,4,2),(7,2,2,2,2)]:run(sh)
    elif task=='pointed':
        for sh in [(2,2,1),(3,2,1),(4,1),(3,3,1),(2,2,1,1),(5,1,1)]:run(sh,'dump')
