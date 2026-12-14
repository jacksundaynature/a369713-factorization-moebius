import json, pathlib, subprocess, time
from independent import witness,packing,refinements,partitions
ROOT=pathlib.Path(__file__).resolve().parent
def bottom(sh):
    return [tuple(int(i==j) for i in range(len(sh))) for j,n in enumerate(sh) for _ in range(n)]
cases=[
 ('A55',bottom((5,5)),[(2,2),(3,3)],-2),
 ('A3333',bottom((3,3,3,3)),[(1,1,1,1)]*3,2),
 ('A633',bottom((6,3,3)),[(1,1,1),(2,1,1),(3,1,1)],3),
 ('A732',bottom((7,3,2)),[(2,1,0),(2,1,1),(3,1,1)],12),
 ('A822',bottom((8,2,2)),[(2,1,0),(3,0,1),(3,1,1)],1),
 ('A122',[(1,0)]*6+[(2,0)]*3+[(0,1)]*2,[(5,1),(7,1)],5),
 ('A5442',[(0,1,0,0)]*2+[(1,1,0,0)]*2+[(0,0,1,0)]*2+[(1,0,1,0)]*2+[(0,0,0,1),(1,0,0,1)],[(1,1,1,0)]*3+[(1,1,0,1),(1,0,1,1)],1),
 ('A20',[(1,)]*5+[(3,)]*5,[(8,),(12,)],-2),
 ('B134',bottom((13,4)),[(6,2),(7,2)],10),
 ('Ziegler19',[(1,),(2,),(2,),(3,),(5,),(6,)],[(4,),(7,),(8,)],-1),
]

def run_upper(name,u,expected=None):
    source=ROOT/(name+'.input');source.write_text(str(len(u))+'\n'+' '.join(map(str,u))+'\n')
    dest=ROOT/(name+'.json');start=time.monotonic()
    subprocess.run([str(ROOT/'upper'),str(source),str(dest)],timeout=1100,check=True)
    row=json.loads(dest.read_text())
    if expected is not None:assert row['mu']==expected,(name,row,expected)
    print(name,row,round(time.monotonic()-start,3),flush=True)
    return row

def finite():
    rows=[]
    for name,u,v,m in cases:
        start=time.monotonic();row=witness(u,v);assert row['mu']==m
        row.update(name=name,u=u,v=v);rows.append(row)
        print(name,row,round(time.monotonic()-start,3),flush=True)
        packing.cache_clear();refinements.cache_clear();partitions.cache_clear()
        (ROOT/'witness_results.json').write_text(json.dumps(rows,indent=2))

def scalar():
    table=[(5,4,3,0,1220),(3,4,4,0,-154),(2,5,4,0,-61),(2,4,5,0,-2),(2,4,4,1,-248),(2,4,3,2,-1594),(2,3,4,2,-1568),(1,4,4,2,-300),(1,3,5,2,-287),(1,6,6,0,-1121),(1,5,7,0,-546),(1,7,6,0,3872),(1,6,7,0,3448),(1,5,8,0,1499),(1,4,9,0,124),(1,6,8,0,-8155),(1,5,9,0,-3302),(1,4,10,0,-450),(2,5,0,7,3079),(3,3,0,8,3309),(2,4,0,8,1492),(3,2,0,9,596),(2,3,0,9,293),(3,3,0,9,-7600)]
    rows=[]
    for n,row in enumerate(table,22):
        *multip,m=row;u=[i for i,num in enumerate(multip,1) for _ in range(num)];assert sum(u)==n
        r=run_upper('scalar_'+str(n),u,m);r.update(n=n,multiplicities=multip);rows.append(r)
        (ROOT/'scalar_results.json').write_text(json.dumps(rows,indent=2))
    for name,u,m in [('W15',[1]*8+[2]*3+[15]*2,-208),('Z16',[1]*6+[2]*4+[16,17],559)]:run_upper(name,u,m)

if __name__=='__main__':
    import sys
    (finite if sys.argv[1]=='finite' else scalar)()
