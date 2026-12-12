# Programs

C programs: `clang -O2 -o NAME NAME.c` (C99; some use `__int128` and pthreads, add `-lpthread` where needed).
Python 3; some scripts need `sympy`. Run from this directory unless noted.

## Exact Möbius values and S(k)

- `mu_ind.py e1 e2 …`: μ(x, top) for every factorization of n = ∏ p_i^{e_i} (exact, Python); e.g. `python3 mu_ind.py 4` for n = 16.
- `muf128x.c`: the same in C with 128-bit integers; argument: the exponent shape, e.g. `./muf128x 42`. Produced
  `data/S_table.tsv` source A (k ≤ 46).
- `sdown.c`: the signed sum S±(2^k) by Möbius inversion over down-sets, without computing μ; `./sdown 42` prints
  `42 -9549989373102`.
- `muext.c`: S(k), S±(k), max|μ| for n = 2^k with external memory: `./muext k threads 3 budgetMB dir` (writes the
  full μ dump `dir/mu_k.txt`). Source D of `data/S_table.tsv` (k ≥ 56).
- `fam.py`, `sweep_ind.py`: Python cross-checks (signed and absolute sums for shapes; sweep over all n ≤ LIMIT).

## Counterexamples to R2

- `a369713_signcheck.py LIMIT` (needs sympy): sign test of R2.H1 for all exponent shapes with n ≤ LIMIT; prints
  the failures, the first one n = 93312.
- `a369713_h2check.py MAXOMEGA`: R2.H2 for all shapes with Ω ≤ MAXOMEGA. Run from the repository root, since it
  reads `compute/a369713_signcheck.py`.

## Rows, cores and the chain formula

- `muN.py "nu" "w"`: μ_𝒩(ν, w) by brute force, e.g. `python3 muN.py "(3,2)" "(9,)"`; imported by several scripts.
- `nrowt.c`, `nrowg2.c`: exact rows μ_𝒩(ν, w) on the support given by the support lemma; `./nrowg2 3,2,2 40` prints
  c_ν(m) for |ν| + m ≤ 40.
- `coredata.py N K`: c_ν(m) for all cores |ν| ≤ N, |ν| + m ≤ K via `nrowg2` (→ `data/coredata_12_40.json`).
- `stressM.sh nu K`: the (M) ratio for one core against its 2-core (→ `data/cM_*.txt`).
- `chain.py a`, `chain2.py`: the equal-length chain formula against `nrowt` (`proofs/chain_formula.md`).
- `peakrule.py FILE`: checks the peak rule against `data/rows_all.txt` (needs sympy).
- `walk.c`: the walk model W_a(n) = μ(2^a, (n+2)^a); `./walk a N` prints a, n, W_a(n) (doubles) (→ `data/y_a.tsv`).

## Merge layer

- `nomerge.py k`: the single-merge-free test of `proofs/merge_vanishing.md` §3.
- `crosscut.py k`: the crosscut recursion against the direct sum (`proofs/crosscut.md` §1).
- `unroll.py k`: μ = −Σ G·X̃ for all ν at size k (`proofs/crosscut.md` §2).
- `xgrowth.py k …`: max |X| over cores; `xt.c`: X̃ from a full μ dump.

## Lexicographic Morse matching (closed route)

- `bhmorse.py k`: Babson–Hersh lexicographic matching on [x, (k)], critical chains (Python).
- `bhinv.py k1 k2`, `bhprefix.py x prefix`, `bhpattern.py x s`: the Lemma (I) counterexample family.
- `skipdp.c`, `skipdp_pm.c`: `./skipdp k` counts chains skippable at every rank (→ `data/skipdp_out.txt`;
  `_pm` uses the opposite label).
- `morse/`: independent C enumerators of critical chains (`bhc*.c`: `./bhc4 k [workers offset maxparts dumpfile]`),
  `bh.py` (Python reference), `keys.py FILE [maxparts]` (key collisions), `sweep.py k`, `classes.py`,
  `breakdown.py`, `runcols.sh` (→ `data/morse/`).

## fc/

Small Python experiments behind individual claims (run from `fc/`; they import `../mu_ind.py` and `ivmu.py`; `ivmu.py` needs numpy):
- `shift.py M`: shift-invariance test (`negative_results.md` §9), e.g. `python3 shift.py 6`.
- `frec.py`: the two-large-parts recursion against exact values (`proofs/two_large_parts.md`).
- `dell.py`, `dsize.py`: D_ℓ and per-size maxima (`negative_results.md` §10).
- `wsum.py`, `wsum2.py`, `wmax.py`: the W sums of conjecture (W) (`conjectures.md` §4).
- `gen.py`, `chk.py`: the generic-core formula (`proofs/upper_bounds.md` §13).
- `assembly.py`, `binrec.py`, `six.py`, `catrec.py`, `iv.py`, `invol.py`: checks of the assembly lemma, the
  bins-of-v recursion, the balanced-6 theorem and the involution.
- the remaining files are earlier experiments, kept as they were used.

## Integral homology of V̄_(a,b) and certificate checking

- `multiset_partition_homology.py a b [certificate.json] [--no-homology]` (Python 3, standard library only; ANS-137,
  not refereed): builds the proper part of V_(a,b) (multisets of nonzero vectors summing to (a,b), ordered by
  merging) and its order complex, prints the f-vector and, unless `--no-homology` is given, the reduced integral
  homology in every degree (unit-pivot elimination over ℤ, then the Smith form of the remaining block). With a
  certificate file it checks ∂z = 0, ∂w = times·z (if a witness is given), the cocycle condition of φ on every
  simplex one dimension up (mod `modulus`, or exactly if it is 0), and φ(z) ≠ 0. Example:
  `python3 multiset_partition_homology.py 4 4 ../data/cert_4_4_torsion.json` prints "certificate in degree 4
  verified (modulus 2, pairing 1, witness multiple 2)" and H̃_4 = ℤ^0 + ℤ/2, H̃_5 = ℤ^8 (about 0.5 s). The two
  certificates confirm Theorem 1(a),(b) of Krstic 2026 (Zenodo, DOI 10.5281/zenodo.24662811), which answered
  Babson–Hersh Question 1.1 first (`proofs/results_2026-12-12a.md` §1). The (5,4)
  run takes about 11 s and 1 GB.

## b3_lemma1/

Programs of the computer-assisted proof of Lemma 1 for b = 3 (`proofs/results_2026-12-12e.md` §1): the model
`model3.py`, the prover `l3tc.py`, the direct run `l3tc_run.py N`, the author's base check `l3allD.py`, and the
Claude referee's independent programs in `referee/`. Usage: `compute/b3_lemma1/README.md`.
