"""Small independent verifier of nonnegative linear-combination certificates.

This file imports neither the symbolic executor nor its linear oracle.
Every certificate establishes inconsistency over the reals, hence integers.
"""
from itertools import chain


def domain(t):
    k,f,obs = t
    n = k+1
    if k == 3:
        forms = [(1,0,0,0),(1,1,0,0),(1,1,1,0),(0,1,0,0),(0,0,1,0),
                 (0,1,1,0),(0,0,0,1),(0,1,0,-1),(0,0,1,-1),(0,1,1,-1)]
        caps = [4]*6+[6]*4
    else:
        forms = [tuple(int(i==j) for i in range(n)) for j in range(n)]
        caps = [4]*k+[6]
    assert len(obs)==len(forms)
    rows = []
    for a,v,c in zip(forms,obs,caps):
        assert -c <= v <= c
        if v < c:
            rows.append(tuple(-x for x in a)+(v,))
        if v > -c:
            rows.append(tuple(a)+(-v,))
    rows += [tuple(int(i==j) for i in range(n))+(0,) for j in range(n)]
    return tuple(rows)


def counterconditions(relation, row, answer):
    row = tuple(row)
    neg = tuple(-x for x in row)
    if relation == 'ge':
        return [(neg[:-1]+(neg[-1]-1,),)] if answer else [(row,)]
    assert relation == 'eq'
    if answer:
        return [(row[:-1]+(row[-1]-1,),), (neg[:-1]+(neg[-1]-1,),)]
    return [(row,neg)]


def verify(rows, weights):
    assert len(weights)==len(rows)
    assert all(type(w) is int and w>=0 for w in weights)
    total = tuple(sum(w*row[i] for w,row in zip(weights,rows)) for i in range(len(rows[0])))
    assert all(v==0 for v in total[:-1]) and total[-1]<0, (total,weights)
    return True


def verify_query(t, query, proofs):
    relation,row,answer = query
    assert relation in ('ge','eq') and type(answer) is bool
    assert len(row)==t[0]+2 and all(type(v) is int for v in row)
    systems = [domain(t)+extra for extra in counterconditions(relation,row,answer)]
    assert len(systems)==len(proofs)
    for system,proof in zip(systems,proofs):
        verify(system,proof)
    return len(systems)
