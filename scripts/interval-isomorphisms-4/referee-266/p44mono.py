def mono(s):
    m=[0]*4
    i=0
    while i<len(s):
        c='uvcd'.index(s[i]); e=1
        if i+1<len(s) and s[i+1].isdigit(): e=int(s[i+1]); i+=1
        m[c]+=e; i+=1
    return tuple(m)
