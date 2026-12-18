"""Run computations strictly sequentially, each with a sub-20-minute limit."""
import subprocess,sys,time,json,resource
jobs=[('sanity.py',[],'sanity_final.log'),('mutations.py',['5','3','8','6'],'mutations_final.log'),('examples.py',['9.8'],'example_9.8_final.log'),('examples.py',['9.16'],'example_9.16_final.log'),('examples.py',['9.20'],'example_9.20_final.log'),('examples.py',['26'],'example_26_final.log'),('outlier.py',[],'outlier.log')]
results=[]
for script,args,log in jobs:
    start=time.monotonic()
    with open(log,'w') as f:
        try:
            p=subprocess.run([sys.executable,script]+args,stdout=f,stderr=subprocess.STDOUT,timeout=1150)
            code=p.returncode
        except subprocess.TimeoutExpired:code='TIMEOUT'
    row={'command':'python3 '+' '.join([script]+args),'log':log,'returncode':code,'elapsed_seconds':time.monotonic()-start,'peak_child_rss_bytes':resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss}
    results.append(row);print(json.dumps(row),flush=True)
    with open('final_results.json','w') as f:json.dump(results,f,indent=2)
