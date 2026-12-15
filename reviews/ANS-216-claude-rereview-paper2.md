# Second-round referee report (ANS-216): revised paper 2, changes only

**Who wrote this.** An AI system (Anthropic's Claude, Opus 5.5), which also wrote the first report (ANS-214). **The reviser of this manuscript is the same model family (Claude).** This round is therefore not an independent cross-family review. It is not human review, and no human has checked the manuscript, the revision, or this report.

**Scope.** The revision is in `claude/REQ-215/` (`paper.md`, 960 lines). I compared it with the first version, `codex/REQ-213/paper.md` (778 lines), by `diff`, and read the reviser's response table (ANS-215). Line numbers below refer to the revised `paper.md`.

I did not run the author's verifier, neither fast nor `--full`, and I did not run Lean. My own checks are new standard-library scripts in `claude/REQ-216/`. They reuse my first-round helper code from `claude/REQ-214/` and import nothing from `verify.py`. I did not use any process-listing commands.

## 0. Summary

| Required revision (ANS-214 §7) | Verdict |
|---|---|
| 1. §5.1: the comparison lists must determine the whole interval, including incidences, and the case of equal upper blocks in (3,2) must be handled | **RESOLVED** |
| 2. Translation in profile (2,2,2) | **RESOLVED** |
| 3. Lemma 5.2, last paragraph: (i)–(iii) | **RESOLVED** |
| 4. Section 10 updated to FactorizationOrder4 | **RESOLVED** |
| 5. Ziegler attribution and risk statement | **RESOLVED** |
| 6. Record the AI referee round | **RESOLVED** (needs a one-line update for this second round) |
| 7. Rendering hazards | **RESOLVED** |

No new mathematical error was found. One new **factual slip** was introduced in the status box (L9; see §5). It is a trivial edit.

**Recommendation: ACCEPT AFTER LISTED TRIVIAL EDITS** (§7).

## 1. New mathematics, read line by line

### Lemma 5.2A (L251–269): interval as a quotient of labelled set partitions — CORRECT
- **Surjectivity.** Compose u→z→v. Every representing partition of an interval element lies in D_x. Correct.
- **Order description.** x(π) ≤ x(π′) holds exactly when some π″ ∈ D_x refines into the image of π′. Both directions are correct.
- **Transfer.** (T1) gives D_x = D_{x′}, because D is defined from G alone. (T2) makes "same image" the same relation for x and x′, and hence makes the order relation the same. The isomorphism follows.
- Applying the first part to x′ needs σ₀ ∈ G_{x′}. This holds by the definition v′ = x′(σ₀); it is implicit in the text.
- **Wording.** L269 says "Under (T1) and (T2), therefore, D_x = D_{x′}", but (T1) alone gives this. See edit E3.

### Lemma 5.2 (L271–330): normalized forests and spectator retention — CORRECT
- **(1)** The case analysis is complete:
  - an active slot that receives a leaf violates (N);
  - an active slot that receives a spectator source is repaired by a slot swap;
  - a spectator slot that receives a foreign occurrence is repaired by a source swap. A fixed spectator cannot be involved, because its source is alone in its own slot.

  Self-loops and cycles are excluded by the strict mass increase. A spectator whose source returns to its own slot with other inputs would need w_j > w_j. I checked that the "permutation of slots" used in the proof changes only which identification builds F, not the partition α(σ), so the statement about partitions is accurate.
- **(2)** Correct. The value of a spectator vertex is the sum of the leaf values below it.
- **(3)** Correct (edge count).
- **(4)** M_w is defined over abstract forests: partitions P with x(P) = x(P₀), together with laminar families. It is therefore independent of availability, as required.
  - Surjectivity: in the relabelled composite, at most min(N_w, M_w) spectators of value w are disturbed, so at least N_w − m_w are fixed. By (iii), the fixed ones are separate blocks of y.
  - Order reflection: the same argument applied along u→z+e→z′+e→v.

  Both arguments are correct. The lifting statement (ii) is right: source permutations act only on the first step and slot permutations only on the last.

### Rank-three spectator data (L332–338) — CORRECT
- **Profile (4).** The laminar families are: empty, a pair, a triple, two disjoint pairs, a pair inside a triple. So M_w = 2 exactly for complementary equal pairs.
- **Profile (3,2).** The only family is a pair inside the triple of an admissible P. This includes P whose pair has the *larger* target value.
- **Profile (2,2,2).** None.
- (N) forces every admissible P to have the same profile. This matches the verifier's `census_caps`.

### Lemma 5.2B (L340–357): signature transfer — CORRECT, including incidences
- **Shape-only edge count.** It gives the leaf-set sizes of roots and spectator vertices for *every* candidate forest, before any values are used. This is the key point, and it is right.
- **Reduction to listed comparisons.** Every comparison needed reduces, after cancelling common leaves, to a disjoint (S,T) in the list, or is decided by positivity (one side empty, or the whole of A in profile (4)). The comparisons needed are:
  - (T1): source values; content equations of candidate forests;
  - (T2): blocks of members of D_x, whose values are x(L_B) for unions of sibling subtrees or for L_j of fixed spectators.
- **Incidences.** Lemma 5.2A transfers the whole interval as a poset, not only atoms and coatoms. Incidences are therefore covered. This closes the gap I raised in ANS-214 §1.
- **Profile (2,2,2) exception.** The single leaf against a disjoint pair is the one comparison outside the list. It is handled correctly: every size-2 block is a whole fibre, so its value is an active slot value, and (N) holds for both assignments.
- **Searching for counterexamples.**
  - I looked for a needed comparison of type (1,2) in (T1) for profile (2,2,2). There is none: there are no spectators, and the root equations are pair against pair.
  - I looked for leaf sets of size 4 or more in (3,2). They cannot occur, because blocks lie inside fibres of size at most 3.

### Comparison lists, scalar projection, conclusion (L359–380) — CORRECT
The (3,2) list now contains every disjoint (S,T) with |S|, |T| ≤ 3, including a pair against its complementary triple. The conclusion is now a complete chain:

1. reduce spectators by Lemma 5.2(4);
2. project to scalars;
3. match the certified row space by the closure test, in sorted leaf order;
4. transport P₀ and L_j;
5. apply Lemma 5.2B;
6. note that the census enumerates the transported configuration.

In step 3 the truth set {h : h·g = 0} equals {h ∈ comparisons : h ∈ E} at both points, so sorted-order identification is legitimate.

### Translation in (2,2,2) (L373) — CORRECT
In gap coordinates, pair–pair and leaf–leaf rows have zero coefficient on g₁, so translation preserves them. Lemma 5.2B makes the discarded singleton–pair data irrelevant.

### Theorem 4.3, hook family (L221) — CORRECT
Uniqueness is now stated for arbitrary z ≤ v. The fork argument is complete:
- the realizations P_x and P_y can be placed in one fixed grouping g, using value-preserving permutations;
- if they are disjoint, merge both pairs; if they share an occurrence, merge the triple inside one fibre.

### Other new text — CORRECT
- Theorem 5.6, L464: the added hypotheses are correct.
- The (B) remark after Proposition 7.4 is correct; I had already recomputed those five lower intervals in round 1.
- The [P1] Theorem B scoping (L109) is accurate.

## 2. Independent recomputation in this round (scripts in `claude/REQ-216/`)

| Claim | My computation | Result |
|---|---|---|
| (3,2) has exactly 659 equality signatures under the enlarged list | Brute force over all sorted 5-tuples with values ≤ 30. The signature is the truth vector of every disjoint comparison with \|S\|, \|T\| ≤ 3 | Exactly **659** distinct signatures are realized. All 659 occur among the representatives in `patterns5.json`, and the 659 representatives have 659 distinct signatures. The old 406 representatives have 406 distinct signatures |
| (4): 36 signatures; (2,2,2): 296 signatures (pair–pair and leaf–leaf only) | Same brute force, values ≤ 20 and ≤ 22 | **36** and **296** |
| (3,2) census: 160 types | My own enumeration, mirroring the census rule: targets from all pairs filtered by (N), spectator candidates from pairs inside complementary triples, all subsets; graphs built by my code; first-round WL invariant | **45,574** (3,2) configurations, **160** distinct invariants, all in the catalogue |
| 57,309 configurations in total | Counts for (4) and (2,2,2) with the same rules (translation for (2,2,2)) | 8,630 + 45,574 + 3,105 = **57,309** |

These agree with Proposition 5.3. The brute-force signature counts confirm, independently of the closure test, that no realizable signature with small values is missing. They do not prove completeness for larger values; the closure test does that.

## 3. The new check `rank3_reduction`

I read the code (`verify.py`, new L417–556).

**What it tests:**
- (i) M_w from enumerating all laminar families (`forest_caps`) equals the census candidates and caps (`census_caps`), for every leaf tuple up to the bound and every target allowed by (N).
- (ii) For every spectator choice, the graph is in the catalogue. It also equals the graph of the certified representative with the same P₀ and spectator leaf sets. This is a direct test of Lemma 5.2B.
- (iii) In (2,2,2), translation by two different constants does not change the type.
- (iv) Adding a spectator of any value whose multiplicity already equals M_w does not change the type. This includes every value with M_w = 0.
- (v) Direct enumeration of rank-3 intervals in small posets, with no reduction.

The paper's description at L414–422 matches the code, and calling these checks "evidence, not proof" is accurate.

**Coverage the paper does not state.** My computation shows how many signatures test (ii) actually reaches:

| Profile | Fast-mode bound | Full-mode bound |
|---|---|---|
| (4) | all 36 (values ≤ 9) | all 36 (values ≤ 11) |
| (3,2) | 188 of 659 (values ≤ 7) | 261 of 659 (values ≤ 8) |
| (2,2,2) | 90 of 296 (values ≤ 6) | 132 of 296 (values ≤ 7) |

This is not an error: the paper never claims full coverage. A reader should still know it (edit E4).

## 4. Section 10 (Lean) against `lean/README.md`

- All seven added rows use names that occur in README §`FactorizationOrder4.lean`. Their scope sentences match the verbatim headers:
  - `factorization_36_not_lower_semimodular`: ∃ x ≠ y covered by z with no common lower cover. Matches.
  - `intervalMoebius_rank_three`: atoms + coatoms − 1 − Σ middles. Matches.
  - `hexagon_interval_disconnected`: rank three, μ = −1, and a predicate taking both values that is constant along comparabilities inside the open interval. "Comparability-closed predicate" is a fair paraphrase.
  - `alternation_failure_5442_card`: 39. The Lean definition `strictIntervalAbove x y` filters `x < z ∧ z ≤ y`, so "39 elements strictly above the lower endpoint and up to the upper one (closed size 40)" is exact.
  - (5,5) rows: rank 8, μ = −2, failure of both (A) and (B). Matches.
  - `certValid_moebius`. Matches.
- The claim that three older names (`intervalMoebius_simple_prime_signed_recurrence`, `bottomAlternating_of_dvd`, `follows_simple_prime_signed_card`) are absent from the README is correct: each has 0 occurrences there. In round 1 I found them as declarations in the Lean files.
- The authorship and compilation sentences agree with the README: Order4 written by Claude, recompiled on 2026-12-15, standard axioms only.
- The "Not formalized" list is accurate.

## 5. Status box, Ziegler, provenance

**Status box, L9 — new factual slip.** It says "the largest taking 886 seconds and 2,614,280,192 bytes peak". According to `verification_full_only_individual.txt`, the 886.3-second check (`positive_5_4_3_2`) peaked at 2,112,700,416 bytes. The 2,614,280,192-byte peak belongs to `positive_4_4_4_2`, which took 337.6 s. See edit E1.

**Status box, L10, and §12, L908.** "The revision has not been refereed again" is now out of date. It should record this second round and that it was done by the same model family as the reviser. See edits E2a–E2c; README L10 also needs the matching change.

**Ziegler (abstract, §1.2, L488, L786, §11.4, [Z86]).** The wording is well calibrated. The mass-19 example and the threshold 18 are called "very probably" Ziegler's, the (A) threshold is "at risk", and a human reading of the scan is recommended. Nothing claims more than "not found in what we could access".

**Provenance, §12.** The role list (Codex author; Claude referee, reviser, coordinator) is accurate. It is honest that referee and reviser share a family. Declining to cite my n ≤ 38 check of (C) is appropriate.

**Fast mode.** The fast-mode omission of the three largest maxima is clearly disclosed at L804, including that Theorem 7.5 depends on them. Good.

## 6. Rendering on GitHub

- No inline `\{`, `\}` or `\#` remains. I checked with grep, and `audit` now enforces it.
- Table cells contain no `|` inside math. (My grep hits on L130–132, L443–447 and L641–642 were regex artefacts spanning two cells; the source is fine.)
- No `$$`. Displays use `math` fences.
- I found nothing else at risk. Only L1 ("Rendering note") remains as a cosmetic oddity; it is optional to remove.

## 7. Recommendation: ACCEPT AFTER LISTED TRIVIAL EDITS

Apply these exact replacements (old → new).

- **E1 (L9)**
  - old: `the four omitted checks were each run individually and PASS, the largest taking 886 seconds and 2,614,280,192 bytes peak.`
  - new: `the four omitted checks were each run individually and PASS; the longest took 886.3 seconds (peak 2,112,700,416 bytes), and the largest peak was 2,614,280,192 bytes.`
- **E2a (L10)**
  - old: `Claude also made the revision.`
  - new: `Claude also made the revision, and a second-round AI review of the changes (Claude, the same model family as the reviser) recommended acceptance after trivial edits.`
- **E2b (L908)**
  - old: `The reviser is the same model family as the referee. The revision has not been refereed again.`
  - new: `The reviser is the same model family as the referee. The same referee reviewed the changes once more (a second round, same model family as the reviser) and recommended acceptance after trivial edits; this is not independent or human review.`
- **E2c (README L10)**
  - old: `- Claude then made this revision. The revision has not been refereed again.`
  - new: `- Claude then made this revision. A second-round AI review of the changes (Claude, the same model family as the reviser) recommended acceptance after trivial edits; no human has reviewed it.`
- **E3 (L269)**
  - old: `Under (T1) and (T2), therefore, $\mathcal D_x=\mathcal D_{x'}$. Moreover, the relation`
  - new: `By (T1), $\mathcal D_x=\mathcal D_{x'}$, since $\mathcal D$ is defined from $\mathcal G$ alone. By (T2), the relation`
- **E4 (L417, end of item (ii))**
  - old: `This tests Lemma 5.2B directly.`
  - new: `This tests Lemma 5.2B directly. The bounded ranges reach all 36 signatures of profile $(4)$, but only 188 of the 659 signatures of $(3,2)$ and 90 of the 296 of $(2,2,2)$ (full mode: 261 and 132).`

**Note on E4.** I computed the coverage numbers with my own script, using the signature definitions of the paper's lists. If the reviser prefers, they can instead state "a proper subset of the signatures of $(3,2)$ and $(2,2,2)$".

No further mathematical revision is needed.
