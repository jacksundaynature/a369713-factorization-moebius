from doubling import *
shapes=[(a,) for a in range(1,7)]+[(1,1),(1,1,1),(1,1,1,1),(1,1,1,1,1),(2,1),(2,2),(3,2)]
with open('small.jsonl','w') as f:
    for mu in shapes:
        r=run(mu,'all');s=json.dumps(r);print(s,flush=True);f.write(s+'\n');f.flush()
