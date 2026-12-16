# Automorphisms and reconstruction of the factorization posets

Read [paper.md](paper.md). It is GitHub-flavoured Markdown with MathJax; inline mathematics uses single dollar signs and displays use `math` fences.

## Status: read this first

- **Written by AI and refereed by AI. No human has checked any proof or computation.**
- The source results come from four research reports by Anthropic Claude (ANS-242, ANS-244, ANS-245, ANS-246, in `../../reviews/`) and three referee reports: two by Claude (ANS-243, ANS-247; the same model family as the author, so not independent review) and one by OpenAI Codex (ANS-248, a different system).
- **The Codex referee found an error that the Claude referee had missed**: the existence claim of a lemma (Lemma 6.3(a) of the paper) was false, with counterexample $\alpha=(3)$, $\beta=(2)$. It was repaired; the repaired form is used throughout the paper, and the conclusions are unchanged. Details: paper Section 11.2 and `inconsistencies.md`.
- **This consolidated manuscript and its verifier were written by Anthropic Claude and refereed only by Anthropic Claude (ANS-249, same model family, not independent review; verdict: publish after replacements).**
- **Novelty is not established; it was checked only as far as our searches reached.** We did not obtain the full text of Ziegler, *On the poset of partitions of an integer* (J. Combin. Theory Ser. A 42, 1986). We therefore do not know whether the one-colour result (the refinement poset of the partitions of an integer $n\ge6$ has no nontrivial automorphism) is already there or elsewhere. That the partition lattice $\Pi_n$ has automorphism group $S_n$ ($n\ge3$) is classical and is cited, but the passage in the source we name was not checked by us. Bounded web searches (MathOverflow and Stack Exchange excluded) found no statement of the main theorems. The paper does not claim to be first.

## What is claimed

Let $V_\lambda$ be the poset of partitions of the multiset with colour multiplicities $\lambda$, ordered by refinement (equivalently, the poset of unordered factorizations of $\prod p_i^{\lambda_i}$), and let $G_\lambda$ be the group of colour permutations preserving $\lambda$.

| Statement | Kind of evidence |
|---|---|
| $\operatorname{Aut}(V_\lambda)=G_\lambda$, acting faithfully, for every shape of mass $\ge6$ (Theorem 1.1(a)) | computer-assisted proof |
| exactly five exceptions of mass $\le5$: $(1,1)$, $(2,1)$, $(3,1)$, $(4)$, $(5)$, with their groups (Theorem 1.1(b)) | finite computation |
| $V_\lambda\cong V_{\lambda'}$ implies $\lambda=\lambda'$, except $V_{(2)}\cong V_{(1,1)}$ (Theorem 1.2) | computer-assisted proof |
| one colour: the integer-partition refinement poset is rigid for every $n\ge6$ (Corollary 1.3) | computer-assisted proof |
| the structural lemmas, the reduction theorems, the one-colour inequality for $n\ge27$, the invariant $D$ and Theorem 6.4 | proof |
| self-duality exactly for mass $\le3$ (Proposition 1.5) | cited from ANS-202 / ANS-203 |

The computer is used for: the automorphism groups and rank vectors of the 29 shapes of mass $\le6$; the one-colour range $6\le n\le26$ (nine exceptional pairs, six of which carry hand-checkable certificates printed in Table 5.1); and the multicolour residue of Theorem 6.4 (778 pairs, 74 not separated by $D$, 25 of mass 7–10 separated by rank vectors). Paper Section 8 lists each premise, its range and its script.

## Reproducing

```sh
python3 verify/run_all.py     # all seven checks; writes verification_summary.txt
python3 verify/check_D.py     # a single check
```

Python 3, standard library only, exact arithmetic. Recorded run (one laptop, Python 3.9.6, 2026-12-16 JST): OVERALL PASS, 7 of 7 checks, 161 seconds, peak resident memory 206 MB (`verification_summary.txt`). The design target is under 30 minutes and under 4 GB.

| Script | Checks | Premise of a proof? |
|---|---|---|
| `check_base.py` | all automorphisms (exact enumeration and an independent upper bound) and rank vectors, all 29 shapes of mass 1–6; the five exceptions and their moved elements | yes (base of the induction) |
| `check_onecolour.py` | $X(n,a)$ vs $Y(n)$ for $6\le n\le26$; coatom counts and Table 5.1; sanity checks of the inequalities ($n\le300$) and of the bounds against exact counts ($n\le80$); rigidity of $V_{(n)}$ for $6\le n\le30$ by colour refinement | parts (2)–(4) yes; the rest no |
| `check_residual.py` | the 22 small shapes; the residue 778 / 704 / 74 / 25; rank-vector separation of the 25; positive controls; brute-force cross-check at mass 7–9 | parts (1)–(3) yes; (4) no |
| `check_D.py` | $D$ from the Hasse diagram vs the combinatorial $D$ (1,340 intervals, mass $\le8$); Lemma 6.2 for $\lvert\nu\rvert\le12$ and the hand counts; Lemma 6.3 bounds (mass $\le10$) and existence (mass $\le12$; the only failure is $\alpha=(3),\beta=(2)$ in $V_{(5)}$) | no (sanity checks of proved lemmas) |
| `check_lemmas.py` | Lemma 3.1 (mass $\le7$), Lemma 3.2 (mass $\le8$), Lemma 4.3 (mass $\le30$), faithfulness (mass $\le8$) | no |
| `check_aut_direct.py` | $\operatorname{Aut}=G_\lambda$ directly for all 67 shapes of mass 7, 8, 9 | no |
| `check_audit.py` | no local paths or e-mail-like strings in the folder; docstrings present | no |

**Ranges lowered with respect to the source reports, to stay within 30 minutes and 4 GB.** Lemma 6.3's bounds are rechecked to mass 10 (the source went to 12); the brute-force (C′) cross-check goes to mass 9 (the Claude referee went to 10); the direct one-colour rigidity check goes to $n=30$ (the Claude referee went to 46); the wide source computations (mass 10, rank vectors to mass 14) are quoted, not replayed. The direct automorphism computation at masses 7–9 uses a light upper bound (orbit–stabilizer along one individualization path with colour refinement, paper Section 8.2) instead of an exhaustive search; an exhaustive method on $(1^8)$ had needed about 105 GB in an earlier referee run, while this one stays near 0.2 GB up to $(1^9)$.

## Files

- `paper.md`: the paper.
- `verify/`: the verifier (`common.py` shared code, `check_*.py` one check each, `run_all.py` the runner). Each script states at its top what it checks and whether it is a premise.
- `verification_summary.txt`: the recorded run.
- `inconsistencies.md`: errors and discrepancies found in the source reports, and how the paper handles them.

Nothing here was submitted anywhere. The coordinator commits and publishes after review.

**Review status (2026-12-16 06:21 JST).** Two AI referee reports: `../../reviews/ANS-249-claude-referee-paper4.md` (same model family as the author; 9 replacements applied) and `../../reviews/ANS-250-codex-referee-paper4.md` (a different AI system; 4 edits applied). Neither found an error in the proofs of the main theorems. The coordinator ran `verify/run_all.py` once before the replacements: OVERALL PASS, 7 checks, about 162 s, peak about 205 MB; the replacements changed text only. No human has checked this paper.

**Lean (2026-12-16 07:40 JST).** `../../lean/Automorphisms.lean` proves Lemma 3.1(a)–(c), Lemma 3.2 and Corollary 3.3 of the paper, and the non-trivial automorphism of the factorization poset of 16 (one of the exceptions of Theorem 1.1(b)), in Lean 4 with Mathlib, standard axioms only. The reduction theorem, the counting arguments, the finite computations and the main theorems are not formalized.

**Lean, continued (2026-12-16 07:47 JST).** `../../lean/Automorphisms2.lean` adds the second half of Theorem 4.2 (an automorphism fixing all singleton coatoms is the identity, under the hypothesis at the smaller mass), the one-colour induction step, and the base case 64 = 2^6. Theorem 5.2 (that the coatom is fixed) is not formalized, so the one-colour theorem is not machine-checked.

**Lean: Corollary 1.3 is machine-checked (2026-12-16 08:04 JST).** `../../lean/Automorphisms3.lean`, theorem `one_colour_rigid`: for every prime p and every n ≥ 6 the factorization poset of p^n has only the identity automorphism. Lean 4 with Mathlib, standard axioms only, no computation outside Lean. The Lean proof does not follow Section 5 of the paper (it avoids the counting inequality and the finite computation for n ≤ 26; see `../../lean/README.md`). The paper text has not been revised to mention this. The multicolour theorems (Theorems 1.1 and 1.2) are not machine-checked.

**Lean: Theorem 1.1(a) for cube-free n (2026-12-16 08:54 JST).** `../../lean/Automorphisms4.lean` proves, with standard axioms only and no computation outside Lean: every automorphism of the factorization poset of n comes from a permutation of the primes when n is squarefree, when n is cube-free and not of the form p²q, and when n = p^k with k ≥ 6. It also proves unconditionally that an automorphism fixing all singleton coatoms is the identity (n not a fifth power of a prime), without the induction hypothesis H1 of the paper. The arguments are local (numbers of upper covers; an adjacency relation on coatoms) and differ from Sections 5–7 of the paper. Shapes with a part ≥ 3 and at least two colours remain covered only by the paper's computer-assisted proof.

**Lean, further (2026-12-16 09:21 JST).** `../../lean/Automorphisms5.lean` extends the machine-checked part of Theorem 1.1(a) to every shape whose parts are all ≤ 2 except possibly one part ≥ 6 (excluding (2,1)), proves that an automorphism mapping one singleton coatom to another preserves the exponent (so hypothesis H2 is not needed in the reduction), and proves faithfulness of the action of prime permutations. Shapes with two parts ≥ 3, or with a part equal to 3, 4 or 5 together with other colours, are not machine-checked.

**Lean: Theorems 1.1(a) and 1.2 are machine-checked (2026-12-16 10:11 JST).** `../../lean/Automorphisms6.lean`: `autFromPrimes_of_six` (for Ω(n) ≥ 6 every automorphism of the factorization poset of n comes from a permutation of the primes) and `expMultiset_eq_of_iso` (isomorphic factorization posets with Ω ≥ 3 have the same multiset of exponents). Lean 4 with Mathlib, standard axioms only, no computation outside Lean. The Lean proof is different from the proof in this paper and uses no finite case list: see `../../lean/README.md` and the outline `../../reviews/ANS-255-claude-condition-C-local.md`. Consequently the main theorems no longer depend on the computations of Section 8 or on the AI refereeing of Sections 4–7; what remains unverified by machine is Theorem 1.1(b) (the groups of the five exceptions, except the example for 16) and the correspondence between the Lean definitions and the paper's (the Lean poset is the poset of multisets of factors > 1 with product n under merging). The paper text has not been revised yet.
