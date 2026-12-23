rows={l.split('|')[1]:l.strip().split('|')[7] for l in open('inputs/cand2.txt')}
_c={}
def st(h):
    f,n=rows[h].split(':')
    if f not in _c: _c[f]=open('inputs/rank6_states/'+f+'.txt').read().split('\n')
    return _c[f][int(n)-1]
