**Computer-assisted result: P1–P5 PASS.** The dependency-free `verify/verify.py` is **400 lines** and exited **0**. Full verification took **155.829 seconds**, with peak RSS **2,624,323,584 bytes**.

All certificate filenames below are relative to `certificates/`.

| Proposition | Certificate files | Stored bytes | Verifier criterion | Time | Result |
|---|---|---:|---|---:|---|
| P1 | `obstruction_{4_4,4_2_2,2_2_2_2,8_2,15}.json.gz` | 2,242 | Reconstructed intervals; integral Morse reductions; checked unit cancellations, exact torsion factors, and cycle/cocycle witnesses | 0.063 s | PASS |
| P2 | `rao_{14,7_3}.json`; `shell_3_3_3.jsonl.gz` | 3,501,720 | Recursive atom orderings; complete facet-by-facet shelling with independently counted maximal chains | 11.568 s | PASS |
| P3 | `obstruction_{15,9_2,5_4,5_2_2,4_3_2,3_2_2_2}.json.gz`; `rational-positive-{8-3,4-4,4-2-2}.json` | 2,681,273 | Exact free-homology witnesses; recomputed boundary ranks modulo 1009 for every positive interval | 137.719 s | PASS |
| P4 | `rao_{14,7_3,3_3_2}.json` | 81,442 | Both Björner–Wachs conditions, checked recursively with memoization | 0.030 s | PASS |
| P5 | `sanity.json` | 2,988 | Literal grouping-order enumeration; element counts, comparable pairs, and Möbius values | 6.442 s | PASS |

The **18 certificates total 6,215,489 bytes**, counting shared files once. The complete working folder totals **6,321,535 bytes**, below the requested 30 MB.

The five P1 rank-six intervals have, respectively,
\[
\widetilde H_3=\mathbb Z/2,\quad(\mathbb Z/2)^2,\quad
(\mathbb Z/2)^6,\quad\mathbb Z/2,\quad\mathbb Z.
\]
Their exact endpoints are checked. Witnesses use verified reduced bases; checked integral chain equivalences connect them to the original simplicial complexes.

For P3’s six negative shapes in the requested order, the verified below-top **(degree, rational Betti number)** pairs are
\[
(3,1),\ (0,1),\ (5,1),\ (5,6),\ (5,1),\ (5,9).
\]
The positive checks cover **19,377**, **1,808**, and **5,946** strict intervals. Modular ranks are at most rational ranks, so vanishing modulo 1009 implies rational vanishing.

P2’s shelling contains **482,598 distinct facets**. Shellability and interval heredity establish the required conclusion for all **41,196** strict intervals of its three maxima. The standard implications are documented in [Wachs’s survey](https://www.math.miami.edu/~wachs/papers/toolnotes.pdf).

P5 checks **30 core shapes**, including the empty core, through mass nine, using **4,659,265 ordered-pair comparisons**. Comparable-pair counts include the diagonal.

**No requested mathematical invariant disagrees with the reports. Search bookkeeping differs:** the new negative search for \(V_{(3,3,3)}\) visits **9,266 failed prefixes**, versus **8,898** in the prior rejection certificate; the dual \(V_{(14)}\) search records **91 failed states / 454 failed prefixes**, versus **87 / 377**. These traversal-dependent counts do not change the conclusions.

**Not verifier-certified:** RAO nonexistence for \(V_{(3,3,3)}\) and RCO nonexistence for \(V_{(14)}\). Both exhaustive searches completed in `generate/shell.py`; their summaries are explicitly not refutation certificates. General classification and all-twos theorems remain outside this finite verifier’s scope.

`README.md` supplies criteria, regeneration commands, measurements, and file sizes; `inventory.tsv` lists retained files. Eight regression tests pass, including rejection of fractional “integer” witnesses and disabled assertions. Optional denied environment probes were abandoned; no required verification remained blocked.

Run:
```sh
python3 verify/verify.py
```

I am an AI system. No human has checked this answer.