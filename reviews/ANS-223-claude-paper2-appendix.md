# ANS-223 — Appendix to paper 2: the classification of (A) beyond four repeated colours

> Written by an AI system (Anthropic Claude). No human has checked it. The appendix has not been separately refereed.

Working copy: `claude/REQ-223/moebius-order/` (a full copy of `public/a369713-factorization-moebius/papers/moebius-order/`; the public folder was not touched). `paper.md` now has **1,248 lines** (960 before).

## 1. The new section (summary)

"Appendix: the classification of (A) beyond four repeated colours", placed after Section 13, statements labelled A.1–A.12, displays (A.0)–(A.5). It opens with a status box: added 2026-12-15, sources ANS-200 (Codex) / ANS-212 (a separate Codex run) / ANS-217 (Claude) / ANS-219 (Claude) / ANS-221 (Claude, unrefereed), appendix not separately refereed, no main-text result depends on it, and the large audits are not replayed.

- **A.1 Statement.** Theorem A.1 (computer-assisted): if the core has at most five parts, or core mass at most 14, then (A) holds exactly when the shape avoids the eight shapes of F_A. Simple colours are allowed, and the eight shapes stay minimal. The proof is written out: the five-part case distinction leads to the seven maxima (A.0); the mass-14 case has exactly 5 cores with six or more parts; the all-twos case uses [P1, Theorem 5.1]. Proposition A.2 (not replayed) tabulates the 5 all-interval audits ((7,2^5), (6,4,2^3), (5,4,3,2^2), (4,4,4,2^2), (3,3,2^4); 82,484,764,794 strict intervals) and describes how they were computed, how the referee recomputed them, the referee's additional mass-14 shapes, and which programs exist where. Also: the consequences (family ranges m ≤ 5/3/2/2; a new minimal obstruction needs at least 6 colours and core mass at least 15), and a note that the (B) classification is excluded because it uses the support-poset input.
- **A.2** Theorem A.3 (fibre-sum identity, full proof), Corollary A.4 (conditional double-colour lemma, normal endpoints).
- **A.3** Normal form (A.2), Proposition A.5 (finitely many templates, the equivalence, generating function (A.3)), the count table, T_(7)(z). The unbounded parameter b is stated as an essential limitation.
- **A.4** Theorem A.6 (Burnside correction, proof), the correction table for the three appending failures, the (5,4,4,2) chain counts.
- **A.5** Why Cor. A.4 does not close the induction ((12,2) has an undecorated pair); the minimal-counterexample framework; Lemma A.7 (fixed blocks), Lemma A.8 (isolated-value recoding) with the referee's missing sentence added, Corollary A.9 (dissociated cores), the class condition (894 triples). Template counts after Lemma A.8 (the two largest entries marked "referee, single implementation"). **Proposition A.10 (double detachment = Proposition C), stated explicitly as a generalisation of the construction in the proof of [P1, Lemma 5.5]**. Corollary A.11, Proposition A.12 ((3,2^6): 35,315,725,381 intervals; program read but not rerun), and the four conditions a minimal failure must satisfy.
- **A.6** Failed approaches, **marked unrefereed** (ANS-221): core-independent pairing, splitting separated pairs, iterating (A.5), closed forms in b, including the conjectured formula (b−1)!(b+k−1)!/k! labelled a conjecture, and direct verification of templates without undecorated pairs.
- **A.7** Table of proved / computer-assisted (replayed or not) / OPEN, followed by this sentence: "Of the finite inputs of this appendix, the bundled verifier recomputes the case distinctions, the class condition, the template counts, the element counts of the audited shapes and the three correction tables, and it tests the identities (A.1) and (A.5) on small shapes. It does **not** recompute the large audits of Propositions A.2 and A.12, the template counts after Lemma A.8, or the computations of Section A.6. Those rest on the original programs in `scripts/moebius-sign/followup-200/` and `scripts/moebius-sign/families-217/`, on the independent recomputation by the referee of [R212] (whose programs are not in the repository), and, for Proposition A.12, on the program reading and small-case comparison in [R219]."
- **A.8** Provenance, as requested: added 2026-12-15; original report Codex, referee a separate Codex run; the appendix written by Claude; not separately refereed (to be updated if it is). It also states "not found in what we could access", and lists the internal reports [R200]–[R221] with relative links.

## 2. Main-text changes (old → new). Theorem statements and numbering are unchanged.

| Place | Old | New |
|---|---|---|
| Status box, Claim | ends at "explicitly stated domains." | adds "An appendix extends the (A) classification to at most five repeated colours or core mass at most fourteen." |
| Status box, Evidence | ends at Lean sentence | adds that the appendix's large audits were recomputed by an AI referee but are not replayed |
| Status box, Replay | fast 14/18, 232.13 s; full "not run as one command" | fast 19/23, 260.38 s, peak 152,371,200 B; full 18/18, 2,150.6 s (coordinator's run, before the appendix); full not rerun since the 5 checks were added (all of them run in fast mode) |
| Status box, Status | "... The unrestricted classification ... remains OPEN." | adds: the appendix collects results refereed by AI later and is not itself refereed |
| Abstract | "... eight minimal forbidden shapes. The unrestricted classification is open." | adds one sentence: the appendix extension (audits not replayed) and the reduction to four families |
| §1 conventions | "Our arguments require no other internal report as a mathematical reference." | adds "(The Appendix, which no result of Sections 1–13 uses, relies on computations recorded in internal reports; see Section A.8.)" |
| §1.1 | 6 items | adds item 7 (appendix, inputs not replayed here) |
| OPEN paragraph after Prop. 7.7 | ends at "is not a premise." | adds that the appendix raises the ranges to m ≤ 5, 3, 2, 2 (refereed, not replayed) and adds reductions |
| §9 | "Every other finite premise of the paper is in fast mode." | "... of Sections 1–13 is in fast mode. The large audits used by the Appendix are in neither mode (Section A.7)." |
| §9 check table | — | adds a row for the 5 `extension_*` checks (fast yes / full yes) |
| §9.2 dependency table | — | adds 4 appendix rows (`certificates/extension.json`) |
| §9 recorded runs | "no file `verification_summary_full.txt` has been produced yet." | "at the time of the revision no file ... had been produced (see the last item below)", and adds two items: the fast run after the appendix, and the coordinator's later full run (18/18) |
| §10 Not formalized | ends at "the eight-obstruction theorem." | adds "everything in the Appendix" |
| §11 item 1 | — | adds "The Appendix narrows the gap ... but does not close it." |
| End of §11 | "The unrefereed five-repeated-colour extension is not used or included as a theorem. Removing every mention ..." | "The five-repeated-colour extension ... has since been refereed by AI and is now presented in the Appendix. No statement or proof of Sections 1–13 uses it ..." |
| §12 roles | — | adds an *Appendix* bullet (Codex / separate Codex run / Claude; not separately refereed) |

Also changed: the README (an appendix bullet under Status; "What is claimed"; the sentence "The unrefereed five-colour extension is not used" removed; the fast-mode description; the recorded runs; `extension.json` in the file list) and `inconsistencies.md` (new item 29: item 11 is updated). The author line on line 5 is unchanged, because the audit checks it verbatim.

Note on an existing inconsistency: before this work the paper said full mode had not been run, while the README and `verification_summary_full.txt` record the coordinator's full run (18/18). I made the paper match the README.

## 3. Checks added to the verifier (`verify/verify.py`; all run in fast mode)

| Check | Content | Time |
|---|---|---:|
| `extension_boundary` | 33,649 cores (≤ 5 parts, parts 2..19): exactly 104 avoid F_A, and they are exactly the cores below the seven maxima (A.0) (matches ANS-212). The cores of mass ≤ 14 with ≥ 6 parts are exactly 5. For ≤ 8 parts and parts ≤ 20 (2,220,075 cores), avoidance ⇔ lying below the four families (bounded corroboration of Prop. 7.7). Class condition: 18 subcores, 894 triples (matches ANS-219) | 10.0 s |
| `extension_templates` | (A.3) by exact power-series products: totals 233 / 28,133 / 1,916,320 / 2,203,809 and T_(7). Direct enumeration of normal endpoint orbits: 9, 12, 13, 26. Element counts of the audited shapes from the generating function (all six, including (7,2^5) 12,466,025 and (3,2^6) 14,160,253) | 0.9 s |
| `extension_fibre` | Builds W′ and L and checks (A.1) on every non-normal endpoint in 6 small shapes: 6,071 endpoints, 279,368 / 282,858 strict intervals, **exactly matching ANS-212's independent totals**. Negative control: treating the two-vertex components as "fresh" gives 1,137 mismatches, so the test is not vacuous | 8.1 s |
| `extension_double_detachment` | (A.5) exhaustively: 11 shapes, 36,677 triples (**matches ANS-219**), plus 117,657 in (4,4,2), (7,2,2), (3,3,2,2). The (12,2) decomposition [19,36] / [−32,−19,−9] | 6.4 s |
| `extension_burnside` | Full preimage P and the τ-fixed subposet (order induced from P) for the three failures; every entry of the χ̃ table and the (5,4,4,2) chain counts | 0.2 s |

New certificate: `certificates/extension.json` (inputs and expected results). The verifier also asserts that F_A and the family cores match the certificate, and it reads the Burnside endpoints from it. `certificate_manifest.json` was updated (11 entries). `run_all.py` gained the 5 checks (23 checks in total; FULL_ONLY unchanged).

Not added (impossible within the limits): the large audits (Python bitsets give out already around (7,2^4) with 477,291 elements), Lemma A.8 itself (proved; only its finite class condition was added), the template counts after Lemma A.8, and ANS-221's computations.

## 4. Verification results

- Fast mode `python3 verify/run_all.py` (Python 3.9.6): **OVERALL PASS, 19 of 23 checks, 260.384 s, peak 152,371,200 B**. The five extension checks took 25.7 s in total. The four NOT RUN checks are the same as before.
- `verification_summary.txt`: the previous fast run is kept, with this run appended below it under a heading.
- After the final text edits I reran `verify.py audit` on its own: PASS (manifest of 11 entries, rendering and privacy pass).
- `--full` was not run, as instructed.
- grep: no local absolute paths or personal names (`/Users`, etc.).

## 5. Things the coordinator should know

1. A full run is now 23 checks. The 5 new checks run in both modes, so the expected increase is about 26 s.
2. When publishing, the appendix's relative links (`../../reviews/ANS-2xx…`, `scripts/moebius-sign/…`) assume the public repository layout. All of ANS-200/212/217/219/221 exist in the public `reviews/`. ANS-212's programs and ANS-221's scripts are not in the public `scripts/`, and the text says so.
3. The appendix is unrefereed. The paragraph to update after review is in A.8 (and the matching sentences in the status box, §12, and the README).
