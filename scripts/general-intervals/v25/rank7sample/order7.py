import csv,random
from collections import Counter
al=[r for r in csv.DictReader(open('delta7s.tsv'),delimiter='\t')]
nd=Counter((r['W'],r['y']) for r in al)
rows=[r for r in al if r['prot_a']=='0' and r['prot_b']=='0'];nu=Counter((r['W'],r['y']) for r in rows)
print('all',len(al),'types',len(nd),'unprot',len(rows),'types',len(nu),'ndelta',Counter(nd[r['W'],r['y']] for r in rows),'orbit',Counter(r['orbit'] for r in rows),'multi&orbit',Counter(r['orbit'] for r in rows if nd[r['W'],r['y']]>1),'size',min(int(r['|I|']) for r in rows),max(int(r['|I|']) for r in rows))
random.seed(7);ix=list(range(len(rows)));random.shuffle(ix)
def pr(i):
    r=rows[i];m=nd[r['W'],r['y']]>1;o=int(r['orbit'])>1
    return 0 if m and o else 1 if m else 2 if o else 3
ix.sort(key=pr);print(Counter(map(pr,ix)))
for j in range(3): open('ord7_%d.txt'%j,'w').write('\n'.join(map(str,ix[j::3])))
