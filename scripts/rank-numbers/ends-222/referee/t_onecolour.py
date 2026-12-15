"""One colour: p(a,k) for k<=8, a<=A. B exceptions at k=3..6 (and k=7,8 for context); A2 for d=1."""
import sys
A = int(sys.argv[1]); KM = 9
p = [[0]*(KM+1) for _ in range(A+1)]  # p[a][k] partitions of a into exactly k parts
p[0][0] = 1
for a in range(1, A+1):
    for k in range(1, KM+1):
        p[a][k] = p[a-1][k-1] + (p[a-k][k] if a >= k else 0)
for k in range(3, 9):
    print("k=%d failures a<=%d:" % (k, A), [a for a in range(1, A+1) if p[a][k]**2 < p[a][k-1]*p[a][k+1]])
