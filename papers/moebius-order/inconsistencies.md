# Source reconciliation (before drafting)

All entries concern supplied AI-produced drafts and reviews; no human verification is implied.

1. **Order and rank.** Use [P1]'s finer-to-coarser order, block count b(u), and r(u,v)=b(u)-b(v). The official one-variable factorization function is the upper column, not the lower column.
2. **Three sign conditions.** (A) concerns all intervals, (B) lower intervals, (C) upper intervals. Containment transports A and B but not C. The one-colour thresholds 19 and 21 are therefore different assertions.
3. **Simple colours.** They preserve A and B in both directions; they force strict C regardless of the old C status. Deleting simple colours in a C classification would be wrong.
4. **Core versus shape.** Latticehood and characteristic-polynomial splitting are statements about the full shape, not its core. They are not preserved by arbitrary simple-colour additions.
5. **Semimodularity.** ANS-202 distinguishes global diamonds from diamonds in every interval. Only the explicitly stated interpretation may be used; universal global upper diamonds do not assert total semimodularity.
6. **Rank-three equality signatures.** ANS-203 §8 repairs the (2,2,2) reduction in ANS-202: translate all six weights to separate pair sums from single leaves while preserving leaf and pair equalities.
7. **Pairing counts.** ANS-202's “exactly two groupings” for the disconnected witnesses must mean two pair-type groupings. Labelled pairing counts can be three (ANS-203 §10).
8. **Disconnected is not sign-wrong.** The two-hexagon interval has rank three and mu=-1; it obstructs local connectivity but satisfies the sign condition.
9. **All-twos status.** ANS-197 calls its inherited all-twos input unrefereed. ANS-199 corrects that status; use the accepted theorem in [P1], not that obsolete qualification.
10. **Bottom strip dependency.** The unrestricted positive strip for B(a,3) in ANS-197/199 depends on a separate universal support-poset certificate not replayed in either report. It is outside [P1]'s theorem and is not silently treated as verified here.
11. **Extension boundary.** ANS-200 extends computations to five repeated colours but is not part of the accepted core sources. No main theorem may depend on it.
12. **Historical thresholds.** Accessible Ziegler material states failure of alternation but not its first occurrence. A secondary sufficient bound does not establish priority for the thresholds 19 or 21.
13. **Literature overstatement.** Mirzavaziri–Yaqubi's accessible introduction says repetition destroys latticehood; small repeated shapes (2), (2,1), and (2,2) contradict that blanket statement. Its simple-prime Möbius formula is a different statement and remains usable.
14. **Hook literature.** The repository's older paraphrase of Babson–Hersh is stronger than [P1]'s qualified comparison. Preserve [P1]'s convention caveat and attribution of the discrepancy to Krstic; do not claim a new correction.
15. **Finite input versus log.** Counts of intervals and historical PASS summaries do not themselves certify incidence inversion or exhaustive sign coverage. Only computations rerun by the supplied standalone verifier will support new computer-assisted propositions.
16. **Lean scope.** The supplied source now includes lattice and simple-prime sign theorems absent from older scope summaries. The stated 2026-12-14 compilation is a coordinator report, not a compilation performed for this manuscript.
17. **Source manuscript status.** [P1]'s body says one manuscript referee report while its updated README records two rounds; use the README's later provenance, without claiming that this new manuscript has already been refereed.
18. **Later literature access information.** During this task a public issue supplied an author-hosted Ziegler preprint link. It resolves to a fourteen-page scan, but text extraction was empty and screenshot calls exposed no readable page content to this run. The paper now distinguishes an available scan link from obtaining and reading the published mathematical text; priority remains unresolved.
19. **Verifier coverage terminology.** The delivered verifier cancels upper-endpoint singleton blocks and canonically renames all remaining coordinates, identifying more lower ideals than whole-shape colour automorphisms alone. The paper describes this exact isomorphism reduction and counts all ambient intervals separately.
20. **Runtime development.** A packed-digit recurrence was tested but was slower than ordinary exact incidence inversion on locally indexed ideals. It was removed from the delivered verifier and manuscript. Marked-coordinate recurrence is the retained acceleration, with its normalization justified explicitly.
21. **Scope of extra closed results.** The separate four-colour (B) and two-colour (C) classifications in the reports are not asserted here. Their universal support-poset input is not part of [P1] or this certificate bundle. The requested one-colour (A)/(B)/(C) results and eight-obstruction (A) classification are retained in full.
22. **Extra reported positive range.** The refereed sign report also checked (7,2^m) through m=4. This bundle checks the seven maxima sufficient for the requested four-colour classification, hence that family through m=3. The stronger historical range is disclosed but is not a premise.

23. **Final resource result.** The complete delivered verifier passed all 16 checks in 782.604 seconds, with peak RSS 2,619,113,472 bytes. The requested ten-minute target was missed and is disclosed in the status box, reproducibility section, README, log, and answer. No mathematical claim was weakened because of elapsed time.

## Revision after the referee report (2026-12-15)

The entries below were added by the reviser (Anthropic Claude) after one AI referee report (also Claude; not human review).

24. **Item 23 is superseded.** The runner now has a fast default mode and a `--full` mode; the timings of the revised package are in `verification_summary.txt` (fast) and `verification_summary_full.txt` (full), and in the paper's status box and Section 9.
25. **Profile (3,2) comparison list.** The first version omitted the comparison of a pair with its complementary triple (two equal active targets) and argued in writing that it was unnecessary; the argument did not cover the self-complementary case. The comparison is now included. `certificates/patterns5.json` was regenerated (406 → 659 representatives); the closure test and the census were rerun (37,773 → 57,309 configurations); the type counts stayed 160 and 1,421.
26. **Completeness argument.** The sentence "each equality signature and spectator selection determines the interval graph" is replaced by Lemmas 5.2A (interval presentation by labelled partitions) and 5.2B (signature transfer), which cover all elements and the order, hence incidences.
27. **Lean reference.** Section 10 now cites `FactorizationOrder4.lean` (written by Claude; recompiled by the coordinator on 2026-12-15), not `FactorizationOrder3.lean`.
28. **Ziegler.** The mass-nineteen example and the one-colour connectivity threshold are now described as very probably Ziegler's, and the one-colour (A) threshold as at risk.

## Appendix added on 2026-12-15

The entry below was added by the appendix author (Anthropic Claude).

29. **Item 11 is updated.** The five-repeated-colour extension of ANS-200 has since been refereed (ANS-212, a separate Codex run), and the later reductions of ANS-217 were refereed by Claude (ANS-219). Both are now presented in an appendix to the paper, together with the unrefereed negative findings of ANS-221. No main-text statement depends on the appendix, as item 11 required. The appendix's large audits are not replayed by the bundled verifier; its small finite inputs are (checks `extension_*`).
