# Supplement: provenance and archival evidence

This supplement records historical observations, not extra premises of Theorems A–C. Current executable evidence is specified in paper.md §8 and Appendix B. No human has verified any proof or computation.

## Archival versus current computations

- The original positive audit reported 41,196 integral interval checks and 12,321 separate connectivity checks (2,655; 2,871; 6,795 at the three maxima). The current proof uses the supplied RAOs and one full shelling, hence all interval links, without those connectivity files.
- The historical rational-classification audit reported 59,522 integral intervals, overlapping the positive bases above. These totals are not additive. The current integral supplement replays all 27,131 additional intervals using the archived referee engines; this is a new execution, not an independent implementation.
- An older Morse reduction for $(3,2,2,2)$ reported chain ranks $(1662,47079,316491,814719,889944,347130)$ in degrees 1–6 and differential ranks $(0,1662,45417,271074,543645,346290)$. These are not outputs of the current core. Its dimensions before final cancellations, in degrees -1–6, are $(0,0,0,0,0,31,176,976)$. Both reported reductions lead to free ranks 9 and 840 in degrees 5 and 6; the current verifier now asserts the entire homology dictionary.
- A second historical whole shelling and a shelling of the 274-element dual interval were reported; the latter had 25,221 facets and 198,500 faces. Neither alternative is required or replayed by the current command.
- Optional historical files are **not supplied**: `connectivity_14.jsonl.gz`, `connectivity_7_3.jsonl.gz`, `connectivity_3_3_3.jsonl.gz`, `replay_connectivity.py`, `shell_2_1.bin`, `shell_dual_obstruction.bin`, `shell_nodes.json`, and `verify_shelling.py`. They are not dependencies of the present proof route.
- The smaller **reported** dual obstruction has 192 elements, from $a\mid a\mid b\mid b\mid c\mid c\mid c\mid ab$ to $abc\mid a^2b^2c^2$. No minimality proof or exhaustive minimality search is asserted. The supplied 274-element rejection certificate is the actual input.
- Separate source reports claim global positive results for $(a,2)$ and $(a,3)$; the latter uses a computer-assisted support model. These claims were not reverified here and are not premises of the local classifications.

## File inventories and historical logs

`certificate_manifest.json` gives current relative filenames, byte counts and SHA-256 values for certificates and verifier sources; it replaces repeated byte inventories in the paper. There are 36 certificate files. The complete shape table is `shape_table.md` (138 data rows). Retained root-level copies of the definition and global programs, old resource logs, and alternative replay logs are historical artifacts; maintained programs are under `verify/`. `verification_summary.txt` is the consolidated current run.

An older timing wrapper and optional process inspection were denied by the sandbox. Those lines were abandoned; the old wrapper's failure is not a failed mathematical check or a successful memory measurement. In this revision, `nice` was refused and the explicitly permitted ordinary priority was used. The host also rejected `setrlimit` with `ValueError`; no hard ceiling is claimed. Sequential children instead use a 3 GiB resident-memory watchdog and report their observed peak usage and elapsed times. These measurements do not retrospectively certify older runs.

## Internal history

`inconsistencies.md` retains the detailed source reconciliation ledger. The manuscript referee report is ANS-209; this revision responds to REQ-210. Earlier source reports (183/184, 190/193, 194/195, 196/198 and 202/203) concern individual ingredients and are not additional adversarial reports on this manuscript.

The original global conjecture omitted the contractible one-colour family; the original CM conjecture omitted the obstructions $(8,2)$ and $(15)$. Section 3's counterexamples also reject a general lower-interval product description and a block-multiplicity-only upper-interval description. The source reviews required strict endpoints in an unused coatom-attachment argument, separate empty-deletion cases in double detachment, and a translated singleton–pair equality in an unused rank-three catalogue. That catalogue (1,421 types) is not imported. The old mass-19 rank-three source example has a mass-18 typo in its prose; neither erroneous list is used here. Optional all-interval multiplicity-five and multiplicity-six data were not independently reproduced and are not premises.

## Source access

The revision consulted the HTML explicitly labelled arXiv:math/0311265v2, 22 August 2018, §5.7. The incidence table in the paper is an explicit calculation from the grouping definition. Its limited comparison does not question the qualitative hook theorem. For Krstic, we read the source files of the Zenodo record; the referee run could not retrieve it. The local manuscript's main theorem (`thm:main`, parts (a)–(c)), certificate discussion and data support the limited attributions in the paper; reading is distinguished from recomputation. The retained record-metadata response is a 403 page, so no unverified record version number or version-specific DOI is asserted; the manuscript date comes from its TeX source. Ziegler's full text remains unavailable and priority remains unresolved. No new novelty claim is made.

## Rendering verification

The source uses GitHub-flavoured Markdown and MathJax, with fenced math displays, explicit star macros, and no raw math bars in table cells. The local rendering check and its limitations are recorded in `rendering_check.json`; it is not a published GitHub preview.
