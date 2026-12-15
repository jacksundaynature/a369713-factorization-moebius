import sys, time, json
from symb import certify
A1, A2 = int(sys.argv[1]), int(sys.argv[2])
out = open(sys.argv[3], 'a')
for a in range(A1, A2+1):
    t = time.time(); res = certify((a,))
    out.write(json.dumps({"beta": [a], "result": str(res), "sec": round(time.time()-t,2)})+"\n"); out.flush()
    print(a, res, round(time.time()-t,1), flush=True)
