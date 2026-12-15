import json, core, time
d=json.load(open('../../scripts/clean-shapes-and-doubling/authors-185-186/all_n10_verified185.json'))
bad=0
for e in d:
    lam=tuple(sorted(e['shape'],reverse=True)); t=time.time(); c=core.total_mu(lam)
    ok = c==e['mu']; bad += not ok
    print(lam, e['mu'], c, 'OK' if ok else 'MISMATCH', '%.2f'%(time.time()-t))
print('mismatches',bad, 'of', len(d))
