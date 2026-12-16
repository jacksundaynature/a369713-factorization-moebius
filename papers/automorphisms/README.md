# Automorphisms and reconstruction of the factorization posets

Read [paper.md](paper.md) (version 3, 2026-12-16). It is GitHub-flavoured Markdown with MathJax; inline mathematics uses single dollar signs and displays use `math` fences.

## Status: read this first

- **Written by AI; the main theorems are machine-checked in Lean 4. No human has checked any proof, computation or formalization.**
- **Lean.** Theorem 1.1 (the complete classification: every automorphism comes from a colour permutation exactly when the shape is not $(2,1)$, $(3,1)$, $(4)$, $(5)$), Theorem 1.2 (shape recovery for all $n,m\ge2$) and Corollary 1.3 are proved in `../../lean/Automorphisms8.lean` (9,379 lines; apart from one added import it contains `Automorphisms.lean`–`Automorphisms7.lean` verbatim as its prefix), with the standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), no `sorry`, no `native_decide`, and no computation outside Lean. The orders of the four exceptional automorphism groups (2, 2, 2, 4) are Lean theorems about the factorization posets of 12, 24, 16, 32 only; they carry over to other primes because posets of the same shape are isomorphic (a combination of Lean isomorphisms, not one Lean declaration). The Lean file also defines the multiset-partition poset $V_\lambda$ (`MultisetPartition`) and proves it isomorphic to the factorization poset (`factorizationPartitionIso`, `multisetPartition_iso_factorization`), proves Lemma 2.5 (`perm_of_autFromPrimes_data`, `autFromPrimes_iff_perm`), states the theorem with literal permutations (`autFromPrimePerm_iff`) and gives $\operatorname{Aut}\cong G_\lambda$ as a group isomorphism for $\Omega\ge3$ (`expPermMulEquiv`). The coordinator's recompilations are recorded in `../../lean/README.md` (the last: exit code 0, about 16 s, 3.7 GB); this revision did not recompile.
- **The proof in the paper is the Lean proof**, rewritten as mathematics (Sections 2–9, each lemma with the name of its Lean declaration). It uses no finite case list beyond the posets of the partitions of 6 and 7 and the four exceptional posets (at most seven elements each), whose finite facts are checked inside Lean by `decide`. This prose reconstruction was written by Anthropic Claude from the Lean source. **Version 3 had one AI referee report (ANS-256, Anthropic Claude, the same model family as the author, so not an independent review); no human has checked it.** The update to `Automorphisms8.lean` was made after that report and has not been refereed; where it might differ, the Lean file is the authority.
- **What remains to be trusted** (paper Section 1.3): that the Lean definitions (`Factorization`/`Refines`, `MultisetPartition`/`PRefines`, `ExpPerm`) say what the paper's definitions say — the isomorphism between the two posets and Lemma 2.5 are in Lean, so only the wording of the definitions needs to be read; the conjugation that restates the theorems for `MultisetPartition s` and the isomorphism between integers of the same shape (combinations of Lean isomorphisms, done on paper); faithfulness for mass ≤ 2 (the colour swap of $(1,1)$ acts trivially); the structure $(\mathbb Z/2)^2$ of the group of order 4 for $(5)$, deduced by hand from the Lean statements; and Lean/Mathlib.
- **Exceptions.** Earlier texts listed five exceptional shapes $(1,1)$, $(2,1)$, $(3,1)$, $(4)$, $(5)$ (those with $\operatorname{Aut}\ne G_\lambda$); $(1,1)$ is only a failure of faithfulness, so the exceptions to "every automorphism is induced by $G_\lambda$" are exactly four. Their groups (Theorem 1.1(b)) were first found by computation; in version 3 the computation (`verify/check_base.py`) is an independent confirmation, not a premise.
- **The earlier proof** (version 2: the invariant $D$, a residue of 778 pairs, the one-colour counting inequality with a computation for $n\le26$) is summarized in Appendix A as independent support. It was refereed by Anthropic Claude (ANS-243, ANS-247, ANS-249; the same model family as the author, so not independent review) and by OpenAI Codex (ANS-248, ANS-250; a different system). **The Codex referee found an error that a Claude referee had missed** (a false existence claim, Lemma A.4(a) of version 3; repaired, conclusions unchanged; `inconsistencies.md`, part A). The main theorems of version 3 no longer depend on that lemma or on any computation outside Lean.
- **Section 7 follows the outline ANS-255** (Anthropic Claude, not refereed); its excluded cases were closed in Lean by a different invariant (two-thin coatoms).
- **Novelty is not established; it was checked only as far as our searches reached.** We did not obtain the full text of Ziegler, *On the poset of partitions of an integer* (J. Combin. Theory Ser. A 42, 1986), so we do not know whether the one-colour result is already there or elsewhere. That the partition lattice $\Pi_n$ has automorphism group $S_n$ ($n\ge3$) is classical; the source we name for it was not opened. Bounded web searches (MathOverflow and Stack Exchange excluded) found no statement of the main theorems. The paper does not claim to be first.

## What is claimed

Let $V_\lambda$ be the poset of partitions of the multiset with colour multiplicities $\lambda$, ordered by refinement (equivalently, the poset of unordered factorizations of $n=\prod p_i^{\lambda_i}$), and let $G_\lambda$ be the group of colour permutations preserving $\lambda$.

| Statement | Kind of evidence | Lean |
|---|---|---|
| every automorphism is induced by $G_\lambda$ if and only if $\lambda\notin\lbrace(2,1),(3,1),(4),(5)\rbrace$ (Theorem 1.1(a)) | Lean | `autFromPrimes_iff` (for every $n\ge2$; the "only if" for all primes) |
| in particular for mass $\ge6$, and for every shape with at least two colours other than $(2,1)$, $(3,1)$ | Lean | `autFromPrimes_of_six`, `autFromPrimes_multi` |
| the same with literal exponent-preserving permutations of the primes; $\operatorname{Aut}\cong G_\lambda$ as groups for non-exceptional shapes of mass $\ge3$ | Lean | `autFromPrimePerm_iff`, `expPermMulEquiv` |
| $G_\lambda$ acts faithfully except for $(1,1)$ | Lean for mass $\ge3$; by hand for mass $\le2$ | `primeMapIso_faithful`, `expPermAut_injective` |
| the groups of the four exceptions: orders 2, 2, 2, 4, generated by exchanges of twin elements (Theorem 1.1(b)) | Lean for $n=12,24,16,32$ only; $(\mathbb Z/2)^2$ for $(5)$ by hand; confirmed by computation | `card_aut_exceptions`, `aut12`, `aut24`, `aut16`, `aut32a`, `aut32b` |
| $V_\lambda\cong V_{\lambda'}$ implies $\lambda=\lambda'$, except $V_{(2)}\cong V_{(1,1)}$ (Theorem 1.2) | Lean (three declarations; their combination is two lines in the paper) | `expMultiset_eq_of_iso` (mass $\ge3$), `iso_iff_small`, `iso_pq_sq` (mass $\le2$), `cardFactors_eq_of_iso` |
| one colour: the integer-partition refinement poset is rigid exactly for $n\ne4,5$ (Corollary 1.3) | Lean ($(\mathbb Z/2)^2$ at $n=5$ by hand) | `one_colour_rigid`, `rigid_pow_small`, `card_aut16`, `card_aut32` |
| translation of Lean's `AutFromPrimes` into "induced by $G_\lambda$" (Lemma 2.5) | Lean | `perm_of_autFromPrimes_data`, `autFromPrimes_iff_perm` |
| the factorization poset of $n$ is $V_\lambda$ ($\lambda$ the prime signature) | Lean | `MultisetPartition`, `factorizationPartitionIso`, `multisetPartition_iso_factorization`, `multisetPartition_map_iso` |
| self-duality exactly for mass $\le3$ (Proposition 1.5) | cited from ANS-202 / ANS-203 | — |

The ingredients of the proof (paper Sections 3–7): an automorphism fixing every factorization with a prime factor is the identity; for one colour, the hooks $\lbrace k,1^{n-k}\rbrace$ are fixed one by one; an automorphism fixing every singleton coatom $\lbrace q,n/q\rbrace$ is the identity unless $n=q^5$; the exponent of $q$ is read off from the elements not below $\lbrace q,n/q\rbrace$ unless $n=a^2b$; singleton coatoms are recognized by universality, double adjacency, the number of lower covers and two-thinness unless $n=p^3r$. Each exclusion is one of the exceptional shapes, and Lean proves that these are genuine exceptions.

## Reproducing

- **Lean:** compile `../../lean/Automorphisms8.lean` in a Mathlib project as described in `../../lean/README.md` (Lean `v4.33.1`, Mathlib `v4.33.1`).
- **Verifier** (independent confirmation of Theorem 1.1(b), and the summarized version-2 proof):

```sh
python3 verify/run_all.py     # all seven checks; writes verification_summary.txt
python3 verify/check_base.py  # a single check
```

Python 3, standard library only, exact arithmetic. Recorded run (one laptop, Python 3.9.6, 2026-12-16 JST): OVERALL PASS, 7 of 7 checks, 170 seconds, peak resident memory 206 MB (`verification_summary.txt`). The design target is under 30 minutes and under 4 GB. **The scripts are unchanged from version 2, and their docstrings use the numbering of version 2**; the correspondence is the table of paper Appendix B.

| Script | Checks | Role in version 3 |
|---|---|---|
| `check_base.py` | all automorphisms (exact enumeration and an independent upper bound) and rank vectors, all 29 shapes of mass 1–6; the five exceptions and their moved elements | independent confirmation of Theorem 1.1(b) (no longer a premise); base of the version-2 proof |
| `check_onecolour.py` | $X(n,a)$ vs $Y(n)$ for $6\le n\le26$; coatom counts and Table A.1; sanity checks of the inequalities; rigidity of $V_{(n)}$ for $6\le n\le30$ by colour refinement | version-2 one-colour proof (Appendix A.2); independent confirmation of Corollary 1.3 for $n\le30$ |
| `check_residual.py` | the 22 small shapes; the residue 778 / 704 / 74 / 25; rank-vector separation of the 25; positive controls; brute-force cross-check at mass 7–9 | version-2 multicolour proof (Appendix A.3) |
| `check_D.py` | the invariant $D$ and Lemmas A.2, A.4 (version 2: Lemmas 6.2, 6.3) | sanity checks (Appendix A.3) |
| `check_lemmas.py` | Lemma 3.1 (mass $\le7$), Lemma 3.2 (mass $\le8$), Lemma A.1 (mass $\le30$), faithfulness (mass $\le8$) | sanity checks of proved lemmas |
| `check_aut_direct.py` | $\operatorname{Aut}=G_\lambda$ directly for all 67 shapes of mass 7, 8, 9 | independent confirmation of Theorem 1.1(a) |
| `check_audit.py` | no local paths or e-mail-like strings in the folder; docstrings present | hygiene |

Ranges lowered with respect to the source reports (to stay within 30 minutes and 4 GB) are listed in version 2 and unchanged: Lemma A.4's bounds to mass 10 (the source went to 12), the brute-force cross-check to mass 9 (a referee went to 10), the one-colour rigidity check to $n=30$ (a referee went to 46).

## Review status

- Version 2 was reviewed by `../../reviews/ANS-249-claude-referee-paper4.md` (same model family as the author; 9 replacements applied) and `../../reviews/ANS-250-codex-referee-paper4.md` (a different AI system; 4 edits applied, 2026-12-16 06:21 JST). Neither found an error in the proofs of the main theorems.
- The Lean formalization was added on 2026-12-16 between 07:40 and 10:11 JST in six files (`Automorphisms.lean`: Section 3 and the example for 16; `Automorphisms2.lean`: the reduction step and the base $2^6$; `Automorphisms3.lean`: Corollary 1.3; `Automorphisms4.lean`: the core and cube-free $n$; `Automorphisms5.lean`: exponents and faithfulness; `Automorphisms6.lean`: condition (C) and the main theorems), each recompiled by the coordinator. A seventh file, `Automorphisms7.lean` (also 2026-12-16), added the classification `autFromPrimes_iff`, the orders of the exceptional groups and shape recovery for $\Omega\le2$. An eighth, `Automorphisms8.lean` (also 2026-12-16, after the referee report ANS-256), added the multiset-partition poset and its isomorphism with the factorization poset, Lemma 2.5, and the group isomorphism.
- **Version 3 had one AI referee report**: `../../reviews/ANS-256-claude-referee-paper4-v3.md` (Anthropic Claude, the same model family as the author, so not an independent review), on the text written against `Automorphisms7.lean`: "publish after replacements", no mathematical error found; its 11 replacements were applied by the coordinator (the most substantive corrected the Lean outline of Proposition 9.4 for 24). The later update to `Automorphisms8.lean` has not been refereed. No human has checked version 3. It replaces the proof of version 2 by the proof of the Lean files and strengthens the statements to what Lean proves.

## Files

- `paper.md`: the paper.
- `verify/`: the verifier (`common.py` shared code, `check_*.py` one check each, `run_all.py` the runner). Each script states at its top what it checks.
- `verification_summary.txt`: the recorded run.
- `inconsistencies.md`: errors and discrepancies found in the sources, in version 2, and between version 2 and the Lean proof, and how the paper handles them.

Nothing here was submitted anywhere. The coordinator commits and publishes after review.
