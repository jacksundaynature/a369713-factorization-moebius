import json, sys, time
from t3_cert import certify
betas = [(13,), (7, 6), (5, 4, 4), (3, 3, 3, 2, 2), (2,)*7, (8, 8), (6, 5, 5), (4, 4, 4, 4), (2,)*8, (41,), (45,), (50,), (55,), (60,)]
au = {}
import glob
for f in glob.glob('../REQ-222/cert_*.jsonl'):
    for l in open(f):
        d = json.loads(l); au[tuple(d['beta'])] = d
for b in betas:
    t = time.time(); r = certify(b)
    a = au.get(tuple(b)) or au.get(tuple(sorted(b, reverse=True)))
    print(json.dumps(r), "| author npoly:", a and a['npoly'], "sec", round(time.time()-t, 1), flush=True)
