"""types of all states: python3 make_types.py r n   (reads out/s{r}-{n}.txt from enum, writes out/types{r}-{n}.pkl)"""
import os, sys, pickle
from multiprocessing import Pool
from types_ import *
def job(a):
    m, rows, E, x, nr = a
    t = type_from_values(m, kernel_vectors(rows, len(m)), E); assert len(t[1]) == nr
    return canon(t)
if __name__ == '__main__':
    r, n = int(sys.argv[1]), int(sys.argv[2])
    with Pool(int(os.environ.get('WORKERS', '4'))) as P: A = P.map(job, list(load_states(f'out/s{r}-{n}.txt', r)), chunksize=50)
    S = sorted(set(A)); pickle.dump(S, open(f'out/types{r}-{n}.pkl', 'wb')); print(f'r={r} n={n} states={len(A)} types={len(S)}')
