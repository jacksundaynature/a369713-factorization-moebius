"""各組香の数(規則は notes.md の出典表による)。すべて全数列挙と公式の両方で出す。"""
from kumiko_core import *
from hits import hit_poly, words_with_caps
from math import log2
import itertools

def entropy(d): return -sum(float(p)*log2(float(p)) for p in d.values() if p)

def report(name,m,n,L):
    d=answer_distribution(m,n,L)
    f=count_feasible_answers_formula(m,n,L)
    assert len(d)==f and sum(d.values())==1
    best=max(d.values()); nb=sum(1 for v in d.values() if v==best)
    print(f"[{name}] m={m} 焚く={n} 試香あり={L}: 起こりうる真の答え {len(d)}(公式 {f}), 最尤の確率 {best} ≈ {float(best):.4f}(最尤の答え {nb} 個), エントロピー {entropy(d):.3f} bit, log2(数) {log2(len(d)):.3f}")
    return d

# 名の分からない香だけ(香図で答える)
for k in (3,4,5):
    d=report({3:"三種香",4:"系図香",5:"源氏香"}[k],(k,)*k,k,())
    bt=Counter(); ct=Counter()
    for a,p in d.items():
        lam=tuple(sorted(Counter(a).values(),reverse=True)); bt[lam]+=p; ct[lam]+=1
    print("   型ごと: "+"; ".join(f"{lam}: {ct[lam]} 図, 型の確率 {bt[lam]}" for lam in sorted(ct,key=lambda l:(-len(l),l))))

# 十炷香: 一二三 各3(試香済み), ウ 1(無試), 10 包すべて
d=report("十炷香(試あり)",(3,3,3,1),10,(0,1,2))
print("   真は一様:", len(set(d.values()))==1)
print("   札(一二三ウ 各3枚)で作れる答えの数:", words_with_caps(10,(3,3,3,3)))
for caps,lab in ((None,"内容(3,3,3,1)の答えから一様"),((3,3,3,3),"札で作れる答えから一様")):
    h=hit_poly((3,3,3,1),caps); tot=sum(h)
    E=Fraction(sum(j*c for j,c in enumerate(h)),tot)
    print(f"   当たり数の分布({lab}, 計 {tot}): {h}; 期待値 {E} ≈ {float(E):.3f}; 皆当たり確率 1/{tot}")
# ウの当たり確率(内容 (3,3,3,1) の一様な答え): 1/10

# 競馬香: 4 種 各3(試香済み), 12 包から 2 包除き 10 包
d=report("競馬香",(3,3,3,3),10,(0,1,2,3))
ct=Counter()
for a,p in d.items(): ct[tuple(sorted(Counter(a).values(),reverse=True))]+=p
print("   内容の型の確率:",{k:str(v) for k,v in ct.items()})

# 菊合香: 秋風 3(試香済み), 白菊 3(無試, 1種のみなので実質ラベル付き), 6 包から 2 包抜き 4 包
d=report("菊合香",(3,3),4,(0,))
rec=Counter()
for a,p in d.items():
    c=Counter(a); kaze=c[0]; kiku=len(a)-kaze
    rec["菊" if kiku>kaze else ("花" if kiku==kaze else "波")]+=p
print("   真の下附の確率:",{k:str(v) for k,v in rec.items()})

# 宇治山香: 5 種 各1(試香の残り), 1 包を焚く
report("宇治山香",(1,1,1,1,1),1,(0,1,2,3,4))

# 小鳥香: A,B 組(各 5 種 1 包)から 1 包ずつ交換し、一方の組 5 包を焚く。試香なし。
dist=Counter()
for a in range(5):
    for b in range(5):
        S=[x for x in range(5) if x!=a]+[b]   # A 組から a を出し b を入れる
        for perm in set(itertools.permutations(S)):
            dist[kernel(perm)]+=Fraction(1,25*len(set(itertools.permutations(S))))
print(f"[小鳥香] 起こりうる答え {len(dist)}; 全部異なる図の確率 {dist[canon_partition([[i] for i in range(5)])]}; 同香 1 対の各図の確率 {sorted(set(v for k,v in dist.items() if len(k)==4))}")
