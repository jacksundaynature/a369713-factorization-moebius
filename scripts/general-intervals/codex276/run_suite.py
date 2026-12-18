"""Run computations strictly sequentially, each with a sub-20-minute limit."""
import subprocess,sys,time,json,resource
jobs=[('sanity.py',[],'sanity.log'),('mutations.py',['5','3','8','6'],'mutations.log'),('examples.py',['9.8'],'example_9.8.log'),('examples.py',['9.16'],'example_9.16.log'),('examples.py',['9.20'],'example_9.20.log'),('examples.py',['26'],'example_26.log'),('enriched.py',['6','7','9','6'],'enriched_6_9.log'),('enriched.py',['5','8','10','7'],'enriched_5_10.log'),('random_search.py',['1000'],'random_1000.log')]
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
    with open('suite_results.json','w') as f:json.dump(results,f,indent=2)
