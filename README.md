# New lower bounds for classical Ramsey numbers

**Version 1.0.0, 2026-12-27.** Poojan Vachharajani, with AI assistance from Anthropic Claude Opus 5.6, Claude Fable 5.2 and OpenAI GPT-6.2 Astra.

## Abstract

This repository gives 50 explicit graphs, one for each of 50 cells R(s,t) of the classical two-colour Ramsey table with 4 ≤ s ≤ 10 and 11 ≤ t ≤ 24. Each graph on N vertices has no clique of size s and no independent set of size t, so R(s,t) ≥ N + 1. On 2026-12-27 each of these bounds was above every public lower bound we located for its cell, by margins from 3 to 444. They include **R(4,11) ≥ 106, R(4,13) ≥ 148, R(4,14) ≥ 169 and R(4,15) ≥ 190**. Most graphs are ordered lifts of small ordered base graphs: blocks of 21 vertices labelled by Z/21 (rows s = 4, 7, 8, 10), or J. A. Liu's six-fold ordered lift, applied once (s = 5) or twice (s = 9). The R(6,14) graph is a circulant. The general constructions include the linear families R(4,t) ≥ 21t − 125 (t ≥ 11) and R(10,t) ≥ 273t − 2666 (t ≥ 11), both Lean theorems. For each cell the repository holds the graph (graph6 and 0/1 matrix), the logs of independent exhaustive checks, a stand-alone Python checker, and the Lean 4 sources of a theorem `N + 1 ≤ classicalRamseyNumber s t`.

R(s,t) is the least N such that every red/blue colouring of the edges of K_N contains a red K_s or a blue K_t. A graph G on N vertices with clique number ω(G) < s and independence number α(G) < t shows R(s,t) > N: colour the edges of G red and the non-edges blue.

## Status

- **Independent review: mathematics PASS for all 50 cells (2026-12-27).** The team's independent reviewer (a different AI system from the one that built the graphs) re-checked every graph with her own programs, the four R(4,t) headline cells also on the final bytes of this release, and the Lean theorems certify the actual graph files. The reviewer keeps priority open: a search of public sources cannot prove that no one found a bound first.
- **"Previous best"** is the largest public lower bound that the team located for the cell on 2026-12-27, in the sources listed in [`novelty/SOURCES.tsv`](novelty/SOURCES.tsv) (the Ramsey graph registry at ramseygraphs.org, J. A. Liu's catalogue, the Leaps in Bounds certificate tree, Radziszowski's dynamic survey DS1 revision 18, arXiv, zbMATH, Zenodo, GitHub and others; a few sources could not be reached and are listed as NOT REACHED). The public table of these numbers changed almost daily in December 2026. "New" here means "above every bound found in those sources", nothing more. It is not a claim of priority. Please repeat the comparison before citing a cell.
- Bounds only: no value of a Ramsey number is claimed.

## Results

"Registry *s-t-n-k*" is graph *k* of order *n* in the registry at ramseygraphs.org; "Liu catalogue" is J. A. Liu's records file; "DS1" is S. Radziszowski's survey *Small Ramsey Numbers*. The full comparison, with the raw columns, is [`novelty/R1_LIVE_R15.tsv`](novelty/R1_LIVE_R15.tsv); a machine-readable summary of this page is [`results.tsv`](results.tsv).

| Cell | New lower bound | Graph order N | Previous best public bound | Source of the previous bound (as recorded on 2026-12-27) | Gain | Review status |
|---|---|---|---|---|---|---|
| **R(4,11)** | **R(4,11) ≥ 106** | 105 | 103 | registry 4-11-102-1: jamesal1 (GitHub user); Liu catalogue K4_K11_n102 (catalogue ID, not an authorship assertion); Leaps in Bounds certificate tree | **+3** | mathematics PASS (independent reviewer, 2026-12-27) |
| **R(4,13)** | **R(4,13) ≥ 148** | 147 | 139 | registry 4-13-138-1: A. Nagda, P. Raghavan, A. Thakurta; Leaps in Bounds certificate tree | **+9** | mathematics PASS (independent reviewer, 2026-12-27) |
| **R(4,14)** | **R(4,14) ≥ 169** | 168 | 152 | Liu catalogue K4_K14_n151 (catalogue ID, not an authorship assertion) | **+17** | mathematics PASS (independent reviewer, 2026-12-27) |
| **R(4,15)** | **R(4,15) ≥ 190** | 189 | 165 | Liu catalogue K4_K15_n164 (catalogue ID, not an authorship assertion) | **+25** | mathematics PASS (independent reviewer, 2026-12-27) |
| R(4,16) | R(4,16) ≥ 214 | 213 | 178 | registry 4-16-177-1: E. Kuznetsov | +36 | mathematics PASS (independent reviewer, 2026-12-27) |
| R(4,17) | R(4,17) ≥ 235 | 234 | 201 | registry 4-17-200-1: Isaac Liu | +34 | mathematics PASS (independent reviewer, 2026-12-27) |
| R(4,18) | R(4,18) ≥ 256 | 255 | 215 | Liu catalogue K4_K18_n214 (catalogue ID, not an authorship assertion) | +41 | mathematics PASS (independent reviewer, 2026-12-27) |
| R(4,19) | R(4,19) ≥ 280 | 279 | 253 | registry 4-19-252-1: jamesal1 (GitHub user); Liu catalogue K4_K19_n252 (catalogue ID, not an authorship assertion) | +27 | mathematics PASS (independent reviewer, 2026-12-27) |
| R(4,20) | R(4,20) ≥ 301 | 300 | 259 | registry 4-20-258-1: jamesal1 (GitHub user); Liu catalogue K4_K20_n258 (catalogue ID, not an authorship assertion) | +42 | mathematics PASS (independent reviewer, 2026-12-27) |
| R(4,21) | R(4,21) ≥ 322 | 321 | 268 | Kanthan, Leslie, Basios, Mike, Lavender, Greg (2026-12-19) | +54 | mathematics PASS (independent reviewer, 2026-12-27) |
| R(4,22) | R(4,22) ≥ 343 | 342 | 314 | Li et al. (unpublished earlier construction); M. Lindsay and J. W. Cain (2015) | +29 | mathematics PASS (independent reviewer, 2026-12-27) |
| R(4,23) | R(4,23) ≥ 364 | 363 | 320 | registry 4-23-319-1: P. J. Chrisbacher; Liu catalogue K4_K23_n319 (catalogue ID, not an authorship assertion) | +44 | mathematics PASS (independent reviewer, 2026-12-27) |
| R(4,24) | R(4,24) ≥ 385 | 384 | 371 | Liu catalogue K4_K24_n370 (catalogue ID, not an authorship assertion) | +14 | mathematics PASS (independent reviewer, 2026-12-27) |
| R(5,17) | R(5,17) ≥ 391 | 390 | 388 | X. Xu, Z. Shao and S. P. Radziszowski (2011) [XSR2] | +3 | mathematics PASS (independent reviewer, 2026-12-27) |
| R(5,18) | R(5,18) ≥ 439 | 438 | 433 | registry 5-18-432-1: Will Mitchell | +6 | mathematics PASS (independent reviewer, 2026-12-27) |
| R(5,20) | R(5,20) ≥ 523 | 522 | 517 | registry 5-20-516-1: Will Mitchell | +6 | mathematics PASS (independent reviewer, 2026-12-27) |
| R(5,21) | R(5,21) ≥ 589 | 588 | 565 | Liu catalogue K5_K21_n564 (catalogue ID, not an authorship assertion) | +24 | mathematics PASS (independent reviewer, 2026-12-27) |
| R(6,14) | R(6,14) ≥ 360 | 359 | 357 | registry 6-14-356-1: E. Kuznetsov; Leaps in Bounds certificate tree | +3 | mathematics PASS (independent reviewer, 2026-12-27) |
| R(7,12) | R(7,12) ≥ 463 | 462 | 420 | registry 7-12-419-1: Byungkun Jang; Leaps in Bounds certificate tree | +43 | mathematics PASS (independent reviewer, 2026-12-27) |
| R(7,13) | R(7,13) ≥ 568 | 567 | 516 | registry 7-13-515-1: TurinTech AI (Artemis), with SimpleRose; Leaps in Bounds certificate tree | +52 | mathematics PASS (independent reviewer, 2026-12-27) |
| R(7,14) | R(7,14) ≥ 673 | 672 | 557 | Liu catalogue K7_K14_n556 (catalogue ID, not an authorship assertion) | +116 | mathematics PASS (independent reviewer, 2026-12-27) |
| R(7,15) | R(7,15) ≥ 799 | 798 | 631 | registry 7-15-630-1: Will Mitchell; Leaps in Bounds certificate tree | +168 | mathematics PASS (independent reviewer, 2026-12-27) |
| R(7,16) | R(7,16) ≥ 925 | 924 | 708 | registry 7-16-707-1: C. J. Beisel | +217 | mathematics PASS (independent reviewer, 2026-12-27) |
| R(7,17) | R(7,17) ≥ 1051 | 1050 | 746 | registry 7-17-745-1: Will Mitchell | +305 | mathematics PASS (independent reviewer, 2026-12-27) |
| R(7,18) | R(7,18) ≥ 1156 | 1155 | 827 | registry 7-18-826-1: Byungkun Jang | +329 | mathematics PASS (independent reviewer, 2026-12-27) |
| R(7,19) | R(7,19) ≥ 1261 | 1260 | 949 | registry 7-19-948-1: Will Mitchell | +312 | mathematics PASS (independent reviewer, 2026-12-27) |
| R(7,20) | R(7,20) ≥ 1366 | 1365 | 1033 | registry 7-20-1032-1: Will Mitchell; Liu catalogue K7_K20_n1032 (catalogue ID, not an authorship assertion) | +333 | mathematics PASS (independent reviewer, 2026-12-27) |
| R(7,21) | R(7,21) ≥ 1471 | 1470 | 1214 | W. Su, H. Luo, G. Li and Q. Li (2002) [SLLL] | +257 | mathematics PASS (independent reviewer, 2026-12-27) |
| R(7,22) | R(7,22) ≥ 1555 | 1554 | 1501 | Liu catalogue K7_K22_n1500 (catalogue ID, not an authorship assertion) | +54 | mathematics PASS (independent reviewer, 2026-12-27) |
| R(7,23) | R(7,23) ≥ 1639 | 1638 | 1513 | DS1 §2.3(h), strengthened term [XSR2] (2011); date of input may differ | +126 | mathematics PASS (independent reviewer, 2026-12-27) |
| R(8,16) | R(8,16) ≥ 967 | 966 | 923 | Liu catalogue K8_K16_n922 (catalogue ID, not an authorship assertion) | +44 | mathematics PASS (independent reviewer, 2026-12-27) |
| R(8,17) | R(8,17) ≥ 1093 | 1092 | 1005 | DS1 §2.3(i), Xu, Xie, Exoo and Radziszowski (2004); date of input may differ | +88 | mathematics PASS (independent reviewer, 2026-12-27) |
| R(8,18) | R(8,18) ≥ 1261 | 1260 | 1134 | registry 8-18-1133-1: Byungkun Jang | +127 | mathematics PASS (independent reviewer, 2026-12-27) |
| R(8,20) | R(8,20) ≥ 1534 | 1533 | 1459 | Byungkun Jang (2026) | +75 | mathematics PASS (independent reviewer, 2026-12-27) |
| R(8,21) | R(8,21) ≥ 1702 | 1701 | 1617 | DS1 §2.3(i), Xu, Xie, Exoo and Radziszowski (2004); date of input may differ | +85 | mathematics PASS (independent reviewer, 2026-12-27) |
| R(8,22) | R(8,22) ≥ 1870 | 1869 | 1669 | Petebacher / ramsey-lift2 (release 2026-12-17) | +201 | mathematics PASS (independent reviewer, 2026-12-27) |
| R(9,14) | R(9,14) ≥ 973 | 972 | 961 | Liu catalogue K9_K14_n960 (catalogue ID, not an authorship assertion) | +12 | mathematics PASS (independent reviewer, 2026-12-27) |
| R(9,15) | R(9,15) ≥ 1225 | 1224 | 1189 | registry 9-15-1188-1: Will Mitchell | +36 | mathematics PASS (independent reviewer, 2026-12-27) |
| R(9,16) | R(9,16) ≥ 1405 | 1404 | 1369 | Liu catalogue K9_K16_n1368 (catalogue ID, not an authorship assertion) | +36 | mathematics PASS (independent reviewer, 2026-12-27) |
| R(9,18) | R(9,18) ≥ 1801 | 1800 | 1729 | Liu catalogue K9_K18_n1728 (catalogue ID, not an authorship assertion) | +72 | mathematics PASS (independent reviewer, 2026-12-27) |
| R(9,19) | R(9,19) ≥ 2089 | 2088 | 1945 | Liu catalogue K9_K19_n1944 (catalogue ID, not an authorship assertion) | +144 | mathematics PASS (independent reviewer, 2026-12-27) |
| R(9,20) | R(9,20) ≥ 2269 | 2268 | 2197 | Liu catalogue K9_K20_n2196 (catalogue ID, not an authorship assertion) | +72 | mathematics PASS (independent reviewer, 2026-12-27) |
| R(9,21) | R(9,21) ≥ 2521 | 2520 | 2449 | Liu catalogue K9_K21_n2448 (catalogue ID, not an authorship assertion) | +72 | mathematics PASS (independent reviewer, 2026-12-27) |
| R(10,14) | R(10,14) ≥ 1219 | 1218 | 1029 | registry 10-14-1028-1: jamesal1 (GitHub user); Liu catalogue K10_K14_n1028 (catalogue ID, not an authorship assertion) | +190 | mathematics PASS (independent reviewer, 2026-12-27) |
| R(10,15) | R(10,15) ≥ 1450 | 1449 | 1313 | registry 10-15-1312-1: himin397 (GitHub user), by a theorem of Xu, Xie, Exoo and Radziszowski; Leaps in Bounds certificate tree | +137 | mathematics PASS (independent reviewer, 2026-12-27) |
| R(10,16) | R(10,16) ≥ 1723 | 1722 | 1422 | registry 10-16-1421-1: Will Mitchell | +301 | mathematics PASS (independent reviewer, 2026-12-27) |
| R(10,19) | R(10,19) ≥ 2542 | 2541 | 2336 | Liu catalogue K10_K19_n2335 (catalogue ID, not an authorship assertion) | +206 | mathematics PASS (independent reviewer, 2026-12-27) |
| R(10,20) | R(10,20) ≥ 2815 | 2814 | 2415 | Liu catalogue K10_K20_n2414 (catalogue ID, not an authorship assertion) | +400 | mathematics PASS (independent reviewer, 2026-12-27) |
| R(10,21) | R(10,21) ≥ 3088 | 3087 | 2711 | registry 10-21-2710-1: Will Mitchell | +377 | mathematics PASS (independent reviewer, 2026-12-27) |
| R(10,22) | R(10,22) ≥ 3361 | 3360 | 2917 | registry 10-22-2916-1: Will Mitchell | +444 | mathematics PASS (independent reviewer, 2026-12-27) |

Rows: R(4,t) for t = 11, 13..24; R(5,t) for t = 17, 18, 20, 21; R(6,14); R(7,t) for t = 12..23; R(8,t) for t = 16, 17, 18, 20, 21, 22; R(9,t) for t = 14, 15, 16, 18, 19, 20, 21; R(10,t) for t = 14, 15, 16, 19, 20, 21, 22.

## Verify in one command

```
python3 verify/verify.py --max-n 200
```

This needs only Python 3.10 or later (standard library). It reads every graph in `graphs/` with its own graph6 parser, checks the vertex count and the `.adj.txt` copy, and runs an exhaustive branch-and-bound search for a clique of size s and for an independent set of size t. With `--max-n 200` it checks the four headline cells R(4,11), R(4,13), R(4,14), R(4,15), in about 6 seconds on 192 CPUs. Drop `--max-n` to run all 50 graphs (add `--time-limit SECONDS` to bound each search); the large ones take long (see [`verify/RESULTS.txt`](verify/RESULTS.txt) for what finished on our machine and in how long). Details and options: [`verify/README.md`](verify/README.md).

The lead's C checker can be run on any graph as well:

```
gcc -O2 -fopenmp -o rcheck verify/rcheck.c
./rcheck graphs/R4_11_n105.g6 4 11      # last line: RESULT PASS: ... R(4,11) >= 106
```

**Results of `verify.py` on our machine** ([`verify/RESULTS.txt`](verify/RESULTS.txt); shared 192-CPU machine, limits of 60 s to 2 h per search). Both searches finished, with no forbidden set, for 13 cells: R(4,11), R(4,13), R(4,14), R(4,15), R(4,16), R(4,17), R(4,18), R(5,17), R(6,14), R(7,12), R(7,13), R(7,14), R(7,15). For 23 more cells the clique search finished (no K_s) but the independence search did not finish within its limit: R(4,19), R(4,20), R(4,21), R(4,22), R(4,23), R(4,24), R(5,18), R(5,20), R(5,21), R(7,16), R(7,17), R(7,18), R(7,19), R(7,20), R(7,21), R(7,22), R(7,23), R(8,16), R(8,17), R(8,18), R(8,20), R(8,21), R(8,22). For the remaining 14 cells neither search finished within 60 s: R(9,14), R(9,15), R(9,16), R(9,18), R(9,19), R(9,20), R(9,21), R(10,14), R(10,15), R(10,16), R(10,19), R(10,20), R(10,21), R(10,22). No search found a forbidden set. An unfinished search is no evidence either way; for those cells the bound rests on the other checks below.

## How the graphs were found

Full definitions and proofs are in [`NOTE.md`](NOTE.md). In short:

- **The 21-label block.** Vertices (u, x) with u = 0..m−1 and x ∈ Z/21. Inside a block, (u,x) and (u,y) are joined when y − x is a unit mod 21. Between blocks u < v, (u,x) and (v,y) are joined when y − x ∈ {3, 6, 7, 12, 14}. This ordered chain has no K_4, and for m ≥ 5 it has no m + 6 pairwise non-adjacent vertices. That gives R(4,t) ≥ 21t − 125 for every t ≥ 11, which covers R(4,11), R(4,13), R(4,14) and R(4,15). Chains with 24 or 27 further vertices, each joined to whole classes (block, label mod 3), give R(4,t) ≥ 21t − 122 for t ≥ 16 and R(4,t) ≥ 21t − 119 for t ≥ 19 (cells R(4,16)..R(4,24)).
- **Block lifts of an ordered base.** Replace every point of an ordered base graph B by a 21-label block; join two blocks completely when their base points are joined, and use the rule {3, 6, 7, 12, 14} otherwise. The independence number of the lift is at most α(B) + 5 (for α(B) ≥ 5), so the search reduces to small ordered bases with no large independent set whose lift has no K_s. The bases for rows 7 and 8 and for R(7,23), R(10,14), R(10,15) were found by computer search: a SAT solver with lazily added clauses, often on bases whose edges depend only on v − u, and local search with SAT steps.
- **R(10,t) for all t ≥ 11.** The base on the integers in which u < v are joined when v − u ∈ {1, 2, 4} or v − u ≥ 5 with v − u ≡ 5, 7, 10 (mod 13), with one extra point in front of it and lifted with 21-label blocks, gives **R(10,t) ≥ 273t − 2666 for every t ≥ 11** (Lean theorem `Opus.Front10.ramsey_front`). A variant with three exceptional base points gives R(10,t) ≥ 273t − 2645; that stronger family is proved by a mathematical reduction plus exact finite certificates, **not** by one Lean theorem. Its graphs give the cells R(10,16) and R(10,19)..R(10,22). These linear families are statements for every t, but they are not above the public table for every t.
- **Six-fold ordered lift (J. A. Liu's construction).** Each base point becomes six vertices (side, label) ∈ {0,1} × Z/3. Opposite sides of a block are joined, joined base points give complete joins, and across a non-edge i < j the vertex (i, side, x) is joined to (j, side, x + 1). The independence number goes up by at most 3 (when α(B) ≥ 3). Applied once to ordered triangle-free bases it gives the R(5,t) cells; applied twice (36 vertices per base point) it gives the R(9,t) cells. The lift is Liu's; the bases were found by the team's searches.
- **R(6,14).** A circulant on Z/359, 122-regular. Its distances below 108 come from a 108-point circulant read off (after multiplying by a unit) from E. Kuznetsov's public (6,14) circulant on 356 vertices; a SAT solver chose the longer distances.

## What is checked, and by what

For each cell `checks/<s>-<t>/` holds the logs listed below. Paths inside the logs refer to the team's working repository; the bytes they check are the files in `graphs/` (each log names the SHA-256 of the graph, also listed in `results.tsv`).

1. **Check 1, the lead's program** ([`verify/rcheck.c`](verify/rcheck.c), `check-lead.log`, `check-lead-long.log`). Exhaustive bit-parallel branch and bound with a greedy-colouring bound, no symmetry assumed, written from scratch for this project. It finished for 15 cells (R(4,11), R(4,13)..R(4,20), R(5,17), R(5,18), R(6,14), R(7,12), R(7,13), R(7,14)). For the other 35 cells it was given a 45-second limit and did not finish; that says nothing for or against those graphs. The log also checks that the graph6 file and the 0/1 matrix agree on every entry and re-tests the reviewer's two attaining sets (a clique of size s − 1 and an independent set of size t − 1), so both thresholds are sharp.
2. **Check 2, the reviewer's program** (`check-reviewer.json`, and `independent-structural-check.log` for R(9,20), R(10,16) and R(10,19)..R(10,22)). The reviewer's own record for the same SHA-256: an archived certificate of her independent program (exhaustive for the small graphs; for the large graphs it uses the structure of the construction, for example a search in the neighbourhood of one vertex after a verified label shift), plus the two attaining sets.
3. **Check 3, the orchestrator's program** ([`verify/orchestrator_mc.py`](verify/orchestrator_mc.py), `check-orchestrator.log`). An independent bitset maximum-clique search with networkx input. It found R(4,13), R(4,14), R(4,15) valid; for R(5,17) and R(6,14) it finished the clique side only.
4. **`verify/verify.py`** (this repository). Based on check 3, standard library only; optionally uses automorphisms listed in `graphs/*.aut.txt`, each verified edge by edge before use (see [`verify/README.md`](verify/README.md) for why this is exact). Results: [`verify/RESULTS.txt`](verify/RESULTS.txt).
5. **Lean 4** (`statement.lean`, `axioms.log`, `formal-check.log`; sources in [`lean/`](lean/)). A theorem `N + 1 ≤ classicalRamseyNumber s t`, where `classicalRamseyNumber` is defined in `lean/SqPack/T13/RamseyBounds.lean` as the least order that forces a red K_s or a blue K_t. `formal-check.log` compares the graph inside the theorem with the released bytes, pair by pair. 35 theorems depend only on the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), so every finite check runs in the Lean kernel; 15 also use `native_decide`, which trusts the Lean compiler. For 5 of the latter (R(10,16), R(10,19)..R(10,22)) the team's reviewer has seen only a private build, not a receipt from the team's shared build. The whole `lean/` folder of this repository, as committed, was built with `lake build` (exit code 0); the axiom reports of that build are in [`lean/BUILD_AXIOMS.txt`](lean/BUILD_AXIOMS.txt) and agree with the counts above. How to rebuild: [`lean/BUILD.md`](lean/BUILD.md).

| Cell | Graph file | Check 1: `rcheck.c` (lead) | Check 2: reviewer record | Check 3: orchestrator | `verify.py` (this repo) | Lean theorem | Lean status |
|---|---|---|---|---|---|---|---|
| R(4,11) | [`R4_11_n105.g6`](graphs/R4_11_n105.g6) | PASS (0.0 s, 1 thread) | record present | not run | PASS | `Opus.R4Kernel.ramsey_4_11_ge_106` | kernel (standard axioms) |
| R(4,13) | [`R4_13_n147.g6`](graphs/R4_13_n147.g6) | PASS (0.3 s, 1 thread) | record present | PASS | PASS | `Opus.R4Kernel.ramsey_4_13_ge_148` | kernel (standard axioms) |
| R(4,14) | [`R4_14_n168.g6`](graphs/R4_14_n168.g6) | PASS (1.2 s, 1 thread) | record present | PASS | PASS | `Opus.R4Kernel.ramsey_4_14_ge_169` | kernel (standard axioms) |
| R(4,15) | [`R4_15_n189.g6`](graphs/R4_15_n189.g6) | PASS (4.9 s, 1 thread) | record present | PASS | PASS | `Opus.R4Kernel.ramsey_4_15_ge_190` | kernel (standard axioms) |
| R(4,16) | [`R4_16_n213.g6`](graphs/R4_16_n213.g6) | PASS (13.5 s, 6 threads) | record present | not run | PASS | `Opus.W16.ramsey_4_16_ge_214` | kernel (standard axioms) |
| R(4,17) | [`R4_17_n234.g6`](graphs/R4_17_n234.g6) | PASS (52.6 s, 6 threads) | record present | not run | PASS | `Opus.W16.ramsey_4_17_ge_235` | kernel (standard axioms) |
| R(4,18) | [`R4_18_n255.g6`](graphs/R4_18_n255.g6) | PASS (189.5 s, 6 threads) | record present | not run | PASS | `Opus.W16.ramsey_4_18_ge_256` | kernel (standard axioms) |
| R(4,19) | [`R4_19_n279.g6`](graphs/R4_19_n279.g6) | PASS (741.2 s, 6 threads) | record present | not run | no K_s; independence side not finished | `Opus.W19.ramsey_4_19_ge_280` | kernel (standard axioms) |
| R(4,20) | [`R4_20_n300.g6`](graphs/R4_20_n300.g6) | PASS (1106.2 s, 16 threads) | record present | not run | no K_s; independence side not finished | `Opus.W19.ramsey_4_20_ge_301` | kernel (standard axioms) |
| R(4,21) | [`R4_21_n321.g6`](graphs/R4_21_n321.g6) | not finished (45 s limit) | record present | not run | no K_s; independence side not finished | `Opus.W19.ramsey_4_21_ge_322` | kernel (standard axioms) |
| R(4,22) | [`R4_22_n342.g6`](graphs/R4_22_n342.g6) | not finished (45 s limit) | record present | not run | no K_s; independence side not finished | `Opus.W19.ramsey_4_22_ge_343` | kernel (standard axioms) |
| R(4,23) | [`R4_23_n363.g6`](graphs/R4_23_n363.g6) | not finished (45 s limit) | record present | not run | no K_s; independence side not finished | `RoundFourteenLedger.ramsey_4_23_ge_364` | kernel (standard axioms) |
| R(4,24) | [`R4_24_n384.g6`](graphs/R4_24_n384.g6) | not finished (45 s limit) | record present | not run | no K_s; independence side not finished | `RoundFourteenLedger.ramsey_4_24_ge_385` | kernel (standard axioms) |
| R(5,17) | [`R5_17_n390.g6`](graphs/R5_17_n390.g6) | PASS (225.3 s, 8 threads) | record present | clique side only (no K_s); independence side not finished | PASS | `Opus.S517.ramsey_5_17_ge_391` | kernel (standard axioms) |
| R(5,18) | [`R5_18_n438.g6`](graphs/R5_18_n438.g6) | PASS (488.3 s, 16 threads) | record present | not run | no K_s; independence side not finished | `Opus.S518.ramsey_5_18_ge_439` | kernel (standard axioms) |
| R(5,20) | [`R5_20_n522.g6`](graphs/R5_20_n522.g6) | not finished (45 s limit) | record present | not run | no K_s; independence side not finished | `Opus.S520.ramsey_5_20_ge_523` | kernel (standard axioms) |
| R(5,21) | [`R5_21_n588.g6`](graphs/R5_21_n588.g6) | not finished (45 s limit) | record present | not run | no K_s; independence side not finished | `Opus.S521.ramsey_5_21_ge_589` | kernel (standard axioms) |
| R(6,14) | [`R6_14_n359.g6`](graphs/R6_14_n359.g6) | PASS (52.1 s, 1 thread) | record present | clique side only (no K_s); independence side not finished | PASS | `Opus.K614.ramsey_6_14_ge_360` | kernel (standard axioms) |
| R(7,12) | [`R7_12_n462.g6`](graphs/R7_12_n462.g6) | PASS (28.3 s, 1 thread) | record present | not run | PASS | `Opus.B712.ramsey_7_12_ge_463` | kernel (standard axioms) |
| R(7,13) | [`R7_13_n567.g6`](graphs/R7_13_n567.g6) | PASS (26.8 s, 8 threads) | record present | not run | PASS | `Opus.B713.ramsey_7_13_ge_568` | kernel (standard axioms) |
| R(7,14) | [`R7_14_n672.g6`](graphs/R7_14_n672.g6) | PASS (119.5 s, 8 threads) | record present | not run | PASS | `Opus.B714.ramsey_7_14_ge_673` | kernel (standard axioms) |
| R(7,15) | [`R7_15_n798.g6`](graphs/R7_15_n798.g6) | not finished (45 s limit) | record present | not run | PASS | `Opus.B715.ramsey_7_15_ge_799` | kernel (standard axioms) |
| R(7,16) | [`R7_16_n924.g6`](graphs/R7_16_n924.g6) | not finished (45 s limit) | record present | not run | no K_s; independence side not finished | `Opus.C716.ramsey_7_16_ge_925` | kernel (standard axioms) |
| R(7,17) | [`R7_17_n1050.g6`](graphs/R7_17_n1050.g6) | not finished (45 s limit) | record present | not run | no K_s; independence side not finished | `Opus.C717.ramsey_7_17_ge_1051` | kernel (standard axioms) |
| R(7,18) | [`R7_18_n1155.g6`](graphs/R7_18_n1155.g6) | not finished (45 s limit) | record present | not run | no K_s; independence side not finished | `Opus.C718.ramsey_7_18_ge_1156` | kernel (standard axioms) |
| R(7,19) | [`R7_19_n1260.g6`](graphs/R7_19_n1260.g6) | not finished (45 s limit) | record present | not run | no K_s; independence side not finished | `Opus.C719.ramsey_7_19_ge_1261` | kernel (standard axioms) |
| R(7,20) | [`R7_20_n1365.g6`](graphs/R7_20_n1365.g6) | not finished (45 s limit) | record present | not run | no K_s; independence side not finished | `Opus.C720.ramsey_7_20_ge_1366` | kernel (standard axioms) |
| R(7,21) | [`R7_21_n1470.g6`](graphs/R7_21_n1470.g6) | not finished (45 s limit) | record present | not run | no K_s; independence side not finished | `Opus.C721.ramsey_7_21_ge_1471` | kernel (standard axioms) |
| R(7,22) | [`R7_22_n1554.g6`](graphs/R7_22_n1554.g6) | not finished (45 s limit) | record present | not run | no K_s; independence side not finished | `Opus.C722.ramsey_7_22_ge_1555` | kernel (standard axioms) |
| R(7,23) | [`R7_23_n1638.g6`](graphs/R7_23_n1638.g6) | not finished (45 s limit) | record present | not run | no K_s; independence side not finished | `Opus.L723g.ramsey_7_23_ge_1639` | native_decide |
| R(8,16) | [`R8_16_n966.g6`](graphs/R8_16_n966.g6) | not finished (45 s limit) | record present | not run | no K_s; independence side not finished | `Opus.C816.ramsey_8_16_ge_967` | kernel (standard axioms) |
| R(8,17) | [`R8_17_n1092.g6`](graphs/R8_17_n1092.g6) | not finished (45 s limit) | record present | not run | no K_s; independence side not finished | `Opus.C817.ramsey_8_17_ge_1093` | kernel (standard axioms) |
| R(8,18) | [`R8_18_n1260.g6`](graphs/R8_18_n1260.g6) | not finished (45 s limit) | record present | not run | no K_s; independence side not finished | `Opus.C818.ramsey_8_18_ge_1261` | kernel (standard axioms) |
| R(8,20) | [`R8_20_n1533.g6`](graphs/R8_20_n1533.g6) | not finished (45 s limit) | record present | not run | no K_s; independence side not finished | `Opus.C820.ramsey_8_20_ge_1534` | kernel (standard axioms) |
| R(8,21) | [`R8_21_n1701.g6`](graphs/R8_21_n1701.g6) | not finished (45 s limit) | record present | not run | no K_s; independence side not finished | `Opus.C821.ramsey_8_21_ge_1702` | kernel (standard axioms) |
| R(8,22) | [`R8_22_n1869.g6`](graphs/R8_22_n1869.g6) | not finished (45 s limit) | record present | not run | no K_s; independence side not finished | `Opus.C822.ramsey_8_22_ge_1870` | kernel (standard axioms) |
| R(9,14) | [`R9_14_n972.g6`](graphs/R9_14_n972.g6) | not finished (45 s limit) | record present | not run | not finished | `Opus.R914.ramsey_9_14_ge_973` | native_decide |
| R(9,15) | [`R9_15_n1224.g6`](graphs/R9_15_n1224.g6) | not finished (45 s limit) | record present | not run | not finished | `Opus.R915.ramsey_9_15_ge_1225` | native_decide |
| R(9,16) | [`R9_16_n1404.g6`](graphs/R9_16_n1404.g6) | not finished (45 s limit) | record present | not run | not finished | `Opus.R916.ramsey_9_16_ge_1405` | native_decide |
| R(9,18) | [`R9_18_n1800.g6`](graphs/R9_18_n1800.g6) | not finished (45 s limit) | record present | not run | not finished | `Opus.R918b.ramsey_9_18_ge_1801` | native_decide |
| R(9,19) | [`R9_19_n2088.g6`](graphs/R9_19_n2088.g6) | not finished (45 s limit) | record present | not run | not finished | `Opus.R919.ramsey_9_19_ge_2089` | native_decide |
| R(9,20) | [`R9_20_n2268.g6`](graphs/R9_20_n2268.g6) | not finished (45 s limit) | record present | not run | not finished | `Opus.R920b.ramsey_9_20_ge_2269` | native_decide |
| R(9,21) | [`R9_21_n2520.g6`](graphs/R9_21_n2520.g6) | not finished (45 s limit) | record present | not run | not finished | `Opus.R921.ramsey_9_21_ge_2521` | native_decide |
| R(10,14) | [`R10_14_n1218.g6`](graphs/R10_14_n1218.g6) | not finished (45 s limit) | record present | not run | not finished | `Opus.L1014c.ramsey_10_14_ge_1219` | native_decide |
| R(10,15) | [`R10_15_n1449.g6`](graphs/R10_15_n1449.g6) | not finished (45 s limit) | record present | not run | not finished | `Opus.L1015c.ramsey_10_15_ge_1450` | native_decide |
| R(10,16) | [`R10_16_n1722.g6`](graphs/R10_16_n1722.g6) | not finished (45 s limit) | record present | not run | not finished | `Opus.X1016.ramsey_10_16_ge_1723` | native_decide; no shared-build receipt yet |
| R(10,19) | [`R10_19_n2541.g6`](graphs/R10_19_n2541.g6) | not finished (45 s limit) | record present | not run | not finished | `Opus.X1019.ramsey_10_19_ge_2542` | native_decide; no shared-build receipt yet |
| R(10,20) | [`R10_20_n2814.g6`](graphs/R10_20_n2814.g6) | not finished (45 s limit) | record present | not run | not finished | `Opus.X1020.ramsey_10_20_ge_2815` | native_decide; no shared-build receipt yet |
| R(10,21) | [`R10_21_n3087.g6`](graphs/R10_21_n3087.g6) | not finished (45 s limit) | record present | not run | not finished | `Opus.X1021.ramsey_10_21_ge_3088` | native_decide; no shared-build receipt yet |
| R(10,22) | [`R10_22_n3360.g6`](graphs/R10_22_n3360.g6) | not finished (45 s limit) | record present | not run | not finished | `Opus.X1022.ramsey_10_22_ge_3361` | native_decide; no shared-build receipt yet |

## Repository layout

| Path | Contents |
|---|---|
| `graphs/R<s>_<t>_n<N>.g6` | the graph in graph6 format |
| `graphs/R<s>_<t>_n<N>.adj.txt` | the same graph as N lines of N characters 0/1 (1 = edge, vertices 0..N−1) |
| `graphs/R<s>_<t>_n<N>.aut.txt` | a few automorphisms of the graph (used, after checking, by `verify.py`) |
| `checks/<s>-<t>/` | logs of checks 1 to 3, the Lean statement, its axiom report and the comparison of the Lean graph with the file |
| `verify/` | `verify.py`, `RESULTS.txt`, the two other checker sources `rcheck.c` and `orchestrator_mc.py` |
| `lean/` | the Lean 4 modules of all 50 theorems and of the general families, with everything they import from the team's library |
| `novelty/` | the comparison with the public table on 2026-12-27 and the list of sources read |
| `NOTE.md` | technical note: constructions, the linear families, what is and is not proved |
| `results.tsv` | one row per cell: bound, previous bound, checks, Lean status, review status |
| `MANIFEST.sha256` | SHA-256 of every file |

## Credits and prior work

Poojan Vachharajani, with AI assistance from Anthropic Claude Opus 5.6, Claude Fable 5.2 and OpenAI GPT-6.2 Astra.

The ordered six-fold lift used for the R(5,t) and R(9,t) cells is J. A. Liu's construction. W. Mitchell published bounds from ordered lifts on 2026-12-23 (Zenodo, DOI 10.5281/zenodo.25579221). The R(6,14) circulant starts from E. Kuznetsov's public circulant. The previous bounds in the table are due to the authors named in its source column. We make no claim that any construction here was found first.

## Licence

Apache License 2.0, see [`LICENSE`](LICENSE). Copyright 2026 Poojan Vachharajani.

## How to cite

```bibtex
@software{vachharajani_ramsey_2026,
  author  = {Vachharajani, Poojan},
  title   = {New lower bounds for classical Ramsey numbers},
  version = {1.0.0},
  date    = {2026-12-27},
  url     = {https://github.com/pj-mathematician/ramsey-lower-bounds},
  note    = {With AI assistance from Anthropic Claude Opus 5.6, Claude Fable 5.2 and OpenAI GPT-6.2 Astra}
}
```

See also [`CITATION.cff`](CITATION.cff).
