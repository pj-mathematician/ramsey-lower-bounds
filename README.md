# Explicit lower bounds for classical Ramsey numbers

**Version 1.1.0 · 2026-12-31.** Poojan Vachharajani, with AI assistance from Anthropic Claude Opus 5.6, Claude Fable 5.2 and OpenAI GPT-6.2 Astra.

**Base graphs first.** The 21-label block occurs in Nagda, Raghavan and Thakurta's [147-vertex graph](https://arxiv.org/abs/2603.09172). The new (8,16) construction uses Geoffrey Exoo's **entire** [46-vertex triangle-free graph](https://www.ramseygraphs.org/graph/3-11-46-1) and J. A. Liu's ordered-lift framework. The 25-point row-four extension, and the extra single and label vertices of the row-eight construction, are this project's work. [Row-eight authors and terms](base-credits.tsv) · [component notices](SOURCE-NOTICES.tsv) · [earlier constructions and references](README-v1.0.1.md#credits-and-prior-work).

## Changelog

Four replacements among 50 cells: **R(4,15) ≥ 191, R(4,17) ≥ 236, R(4,18) ≥ 257, R(8,16) ≥ 1017**. These gain 1, 1, 1 and **25** over the strongest public bounds located on December 31. For R(8,16) that is 25 above Will Mitchell's 992 posted on December 31, and 50 above this repository's own v1.0.1 bound of 967. [Construction and proof](ROW4.md): **R(4,t) ≥ 21t − 121 for all t ≥ 17**. It attains the best lower bounds found for t = 17,18; the previously published 21t − 119 is two stronger for every t ≥ 19. Keep 21t − 125 from t = 11. The [technical note](NOTE.md) also covers Liu's six-fold lift, the circulant and the row-ten families. See the [v1.0.1 README](README-v1.0.1.md) for the original release.

## Results

R(s,t) is the least order at which every two-colouring has a red K_s or a blue K_t. For each row, colour the edges of the linked order-N graph red and distinct nonedges blue: neither forbidden clique exists. The bound is **N+1**, not N, and is not an equality claim.

“Previous public” includes this project's own public witnesses. “New” means above the sources found **on the comparison date of that row**, not a worldwide priority claim. The 46 unchanged rows retain their historical comparison; this is not a new claim that each is still best. See [row four](novelty/R1-row4.md), [row eight](novelty/R1-row8.md), [earlier sources](novelty/SOURCES.tsv), and the [machine-readable table](results.tsv).

| Cell | Bound | Order | Previous public | Gain | Previous source | Comparison (UTC) |
|---|---:|---:|---:|---:|---|---|
| R(4,11) | **106** | [105](graphs/R4_11_n105.g6) | 103 | +3 | registry 4-11-102-1: jamesal1 (GitHub user); Liu catalogue K4_K11_n102 (catalogue ID, not an authorship assertion); Leaps in Bounds certificate tree ([source 1](https://www.ramseygraphs.org/graph/4-11-102-1) · [source 2](https://github.com/jamesal1/ramsey_records/blob/main/records/K4_K11_n102.md) · [source 3](https://github.com/daniel-munro/leaps-in-bounds/blob/main/certificates/ramsey/ramsey-4-11-lower-103.yml)) | 2026-12-27 |
| R(4,13) | **148** | [147](graphs/R4_13_n147.g6) | 139 | +9 | registry 4-13-138-1: A. Nagda, P. Raghavan, A. Thakurta; Leaps in Bounds certificate tree ([source 1](https://www.ramseygraphs.org/graph/4-13-138-1) · [source 2](https://github.com/daniel-munro/leaps-in-bounds/blob/main/certificates/ramsey/ramsey-4-13-lower-139.yml)) | 2026-12-27 |
| R(4,14) | **169** | [168](graphs/R4_14_n168.g6) | 152 | +17 | Liu catalogue K4_K14_n151 (catalogue ID, not an authorship assertion) ([source 1](https://github.com/jamesal1/ramsey_records/blob/main/records/K4_K14_n151.md)) | 2026-12-27 |
| R(4,15) | **191** | [190](graphs/R4_15_n190.g6) | 190 | +1 | registry 4-15-189-1: Poojan Vachharajani ([source 1](https://www.ramseygraphs.org/graph/4-15-189-1)) | 2026-12-31 |
| R(4,16) | **214** | [213](graphs/R4_16_n213.g6) | 178 | +36 | registry 4-16-177-1: E. Kuznetsov ([source 1](https://www.ramseygraphs.org/graph/4-16-177-1)) | 2026-12-27 |
| R(4,17) | **236** | [235](graphs/R4_17_n235.g6) | 235 | +1 | registry 4-17-234-1: Poojan Vachharajani ([source 1](https://www.ramseygraphs.org/graph/4-17-234-1)) | 2026-12-31 |
| R(4,18) | **257** | [256](graphs/R4_18_n256.g6) | 256 | +1 | registry 4-18-255-1: Poojan Vachharajani ([source 1](https://www.ramseygraphs.org/graph/4-18-255-1)) | 2026-12-31 |
| R(4,19) | **280** | [279](graphs/R4_19_n279.g6) | 253 | +27 | registry 4-19-252-1: jamesal1 (GitHub user); Liu catalogue K4_K19_n252 (catalogue ID, not an authorship assertion) ([source 1](https://www.ramseygraphs.org/graph/4-19-252-1) · [source 2](https://github.com/jamesal1/ramsey_records/blob/main/records/K4_K19_n252.md)) | 2026-12-27 |
| R(4,20) | **301** | [300](graphs/R4_20_n300.g6) | 259 | +42 | registry 4-20-258-1: jamesal1 (GitHub user); Liu catalogue K4_K20_n258 (catalogue ID, not an authorship assertion) ([source 1](https://www.ramseygraphs.org/graph/4-20-258-1) · [source 2](https://github.com/jamesal1/ramsey_records/blob/main/records/K4_K20_n258.md)) | 2026-12-27 |
| R(4,21) | **322** | [321](graphs/R4_21_n321.g6) | 268 | +54 | Kanthan, Leslie, Basios, Mike, Lavender, Greg (2026-12-19) ([source 1](https://doi.org/10.5281/zenodo.25417647)) | 2026-12-27 |
| R(4,22) | **343** | [342](graphs/R4_22_n342.g6) | 314 | +29 | Li et al. (unpublished earlier construction); M. Lindsay and J. W. Cain (2015) ([source 1](https://arxiv.org/abs/1510.06102); original unpublished URL not confirmed) | 2026-12-27 |
| R(4,23) | **364** | [363](graphs/R4_23_n363.g6) | 320 | +44 | registry 4-23-319-1: P. J. Chrisbacher; Liu catalogue K4_K23_n319 (catalogue ID, not an authorship assertion) ([source 1](https://www.ramseygraphs.org/graph/4-23-319-1) · [source 2](https://github.com/jamesal1/ramsey_records/blob/main/records/K4_K23_n319.md)) | 2026-12-27 |
| R(4,24) | **385** | [384](graphs/R4_24_n384.g6) | 371 | +14 | Liu catalogue K4_K24_n370 (catalogue ID, not an authorship assertion) ([source 1](https://github.com/jamesal1/ramsey_records/blob/main/records/K4_K24_n370.md)) | 2026-12-27 |
| R(5,17) | **391** | [390](graphs/R5_17_n390.g6) | 388 | +3 | X. Xu, Z. Shao and S. P. Radziszowski (2011) [XSR2] ([source 1](https://doi.org/10.1137/10080868X)) | 2026-12-27 |
| R(5,18) | **439** | [438](graphs/R5_18_n438.g6) | 433 | +6 | registry 5-18-432-1: Will Mitchell ([source 1](https://www.ramseygraphs.org/graph/5-18-432-1)) | 2026-12-27 |
| R(5,20) | **523** | [522](graphs/R5_20_n522.g6) | 517 | +6 | registry 5-20-516-1: Will Mitchell ([source 1](https://www.ramseygraphs.org/graph/5-20-516-1)) | 2026-12-27 |
| R(5,21) | **589** | [588](graphs/R5_21_n588.g6) | 565 | +24 | Liu catalogue K5_K21_n564 (catalogue ID, not an authorship assertion) ([source 1](https://github.com/jamesal1/ramsey_records/blob/main/records/K5_K21_n564.md)) | 2026-12-27 |
| R(6,14) | **360** | [359](graphs/R6_14_n359.g6) | 357 | +3 | registry 6-14-356-1: E. Kuznetsov; Leaps in Bounds certificate tree ([source 1](https://www.ramseygraphs.org/graph/6-14-356-1) · [source 2](https://github.com/daniel-munro/leaps-in-bounds/blob/main/certificates/ramsey/ramsey-6-14-lower-357.yml)) | 2026-12-27 |
| R(7,12) | **463** | [462](graphs/R7_12_n462.g6) | 420 | +43 | registry 7-12-419-1: Byungkun Jang; Leaps in Bounds certificate tree ([source 1](https://www.ramseygraphs.org/graph/7-12-419-1) · [source 2](https://github.com/daniel-munro/leaps-in-bounds/blob/main/certificates/ramsey/ramsey-7-12-lower-420.yml)) | 2026-12-27 |
| R(7,13) | **568** | [567](graphs/R7_13_n567.g6) | 516 | +52 | registry 7-13-515-1: TurinTech AI (Artemis), with SimpleRose; Leaps in Bounds certificate tree ([source 1](https://www.ramseygraphs.org/graph/7-13-515-1) · [source 2](https://github.com/daniel-munro/leaps-in-bounds/blob/main/certificates/ramsey/ramsey-7-13-lower-516.yml)) | 2026-12-27 |
| R(7,14) | **673** | [672](graphs/R7_14_n672.g6) | 557 | +116 | Liu catalogue K7_K14_n556 (catalogue ID, not an authorship assertion) ([source 1](https://github.com/jamesal1/ramsey_records/blob/main/records/K7_K14_n556.md)) | 2026-12-27 |
| R(7,15) | **799** | [798](graphs/R7_15_n798.g6) | 631 | +168 | registry 7-15-630-1: Will Mitchell; Leaps in Bounds certificate tree ([source 1](https://www.ramseygraphs.org/graph/7-15-630-1) · [source 2](https://github.com/daniel-munro/leaps-in-bounds/blob/main/certificates/ramsey/ramsey-7-15-lower-631.yml)) | 2026-12-27 |
| R(7,16) | **925** | [924](graphs/R7_16_n924.g6) | 708 | +217 | registry 7-16-707-1: C. J. Beisel ([source 1](https://www.ramseygraphs.org/graph/7-16-707-1)) | 2026-12-27 |
| R(7,17) | **1051** | [1050](graphs/R7_17_n1050.g6) | 746 | +305 | registry 7-17-745-1: Will Mitchell ([source 1](https://www.ramseygraphs.org/graph/7-17-745-1)) | 2026-12-27 |
| R(7,18) | **1156** | [1155](graphs/R7_18_n1155.g6) | 827 | +329 | registry 7-18-826-1: Byungkun Jang ([source 1](https://www.ramseygraphs.org/graph/7-18-826-1)) | 2026-12-27 |
| R(7,19) | **1261** | [1260](graphs/R7_19_n1260.g6) | 949 | +312 | registry 7-19-948-1: Will Mitchell ([source 1](https://www.ramseygraphs.org/graph/7-19-948-1)) | 2026-12-27 |
| R(7,20) | **1366** | [1365](graphs/R7_20_n1365.g6) | 1033 | +333 | registry 7-20-1032-1: Will Mitchell; Liu catalogue K7_K20_n1032 (catalogue ID, not an authorship assertion) ([source 1](https://www.ramseygraphs.org/graph/7-20-1032-1) · [source 2](https://github.com/jamesal1/ramsey_records/blob/main/records/K7_K20_n1032.md)) | 2026-12-27 |
| R(7,21) | **1471** | [1470](graphs/R7_21_n1470.g6) | 1214 | +257 | W. Su, H. Luo, G. Li and Q. Li (2002) [SLLL] ([source 1](https://doi.org/10.1016/S0012-365X(01)00283-7)) | 2026-12-27 |
| R(7,22) | **1555** | [1554](graphs/R7_22_n1554.g6) | 1501 | +54 | Liu catalogue K7_K22_n1500 (catalogue ID, not an authorship assertion) ([source 1](https://github.com/jamesal1/ramsey_records/blob/main/records/K7_K22_n1500.md)) | 2026-12-27 |
| R(7,23) | **1639** | [1638](graphs/R7_23_n1638.g6) | 1513 | +126 | DS1 §2.3(h), strengthened term [XSR2] (2011); date of input may differ ([source 1](https://doi.org/10.37236/21) · [source 2](https://doi.org/10.1137/10080868X)) | 2026-12-27 |
| R(8,16) | **1017** | [1016](graphs/R8_16_n1016.g6) | 992 | +25 | registry 8-16-991-1: Will Mitchell (willmitchell) ([source 1](https://www.ramseygraphs.org/graph/8-16-991-1)) | 2026-12-31 |
| R(8,17) | **1093** | [1092](graphs/R8_17_n1092.g6) | 1005 | +88 | DS1 §2.3(i), Xu, Xie, Exoo and Radziszowski (2004); date of input may differ ([source 1](https://doi.org/10.37236/21) · [source 2](https://doi.org/10.37236/1788)) | 2026-12-27 |
| R(8,18) | **1261** | [1260](graphs/R8_18_n1260.g6) | 1134 | +127 | registry 8-18-1133-1: Byungkun Jang ([source 1](https://www.ramseygraphs.org/graph/8-18-1133-1)) | 2026-12-27 |
| R(8,20) | **1534** | [1533](graphs/R8_20_n1533.g6) | 1459 | +75 | Byungkun Jang (2026) ([source 1](https://github.com/8rulerstar/ramsey-lower-bounds/tree/main/seven-position-gluing)) | 2026-12-27 |
| R(8,21) | **1702** | [1701](graphs/R8_21_n1701.g6) | 1617 | +85 | DS1 §2.3(i), Xu, Xie, Exoo and Radziszowski (2004); date of input may differ ([source 1](https://doi.org/10.37236/21) · [source 2](https://doi.org/10.37236/1788)) | 2026-12-27 |
| R(8,22) | **1870** | [1869](graphs/R8_22_n1869.g6) | 1669 | +201 | Petebacher / ramsey-lift2 (release 2026-12-17) ([source 1](https://github.com/Petebacher/ramsey-lift2/releases/tag/v1.0)) | 2026-12-27 |
| R(9,14) | **973** | [972](graphs/R9_14_n972.g6) | 961 | +12 | Liu catalogue K9_K14_n960 (catalogue ID, not an authorship assertion) ([source 1](https://github.com/jamesal1/ramsey_records/blob/main/records/K9_K14_n960.md)) | 2026-12-27 |
| R(9,15) | **1225** | [1224](graphs/R9_15_n1224.g6) | 1189 | +36 | registry 9-15-1188-1: Will Mitchell ([source 1](https://www.ramseygraphs.org/graph/9-15-1188-1)) | 2026-12-27 |
| R(9,16) | **1405** | [1404](graphs/R9_16_n1404.g6) | 1369 | +36 | Liu catalogue K9_K16_n1368 (catalogue ID, not an authorship assertion) ([source 1](https://github.com/jamesal1/ramsey_records/blob/main/records/K9_K16_n1368.md)) | 2026-12-27 |
| R(9,18) | **1801** | [1800](graphs/R9_18_n1800.g6) | 1729 | +72 | Liu catalogue K9_K18_n1728 (catalogue ID, not an authorship assertion) ([source 1](https://github.com/jamesal1/ramsey_records/blob/main/records/K9_K18_n1728.md)) | 2026-12-27 |
| R(9,19) | **2089** | [2088](graphs/R9_19_n2088.g6) | 1945 | +144 | Liu catalogue K9_K19_n1944 (catalogue ID, not an authorship assertion) ([source 1](https://github.com/jamesal1/ramsey_records/blob/main/records/K9_K19_n1944.md)) | 2026-12-27 |
| R(9,20) | **2269** | [2268](graphs/R9_20_n2268.g6) | 2197 | +72 | Liu catalogue K9_K20_n2196 (catalogue ID, not an authorship assertion) ([source 1](https://github.com/jamesal1/ramsey_records/blob/main/records/K9_K20_n2196.md)) | 2026-12-27 |
| R(9,21) | **2521** | [2520](graphs/R9_21_n2520.g6) | 2449 | +72 | Liu catalogue K9_K21_n2448 (catalogue ID, not an authorship assertion) ([source 1](https://github.com/jamesal1/ramsey_records/blob/main/records/K9_K21_n2448.md)) | 2026-12-27 |
| R(10,14) | **1219** | [1218](graphs/R10_14_n1218.g6) | 1029 | +190 | registry 10-14-1028-1: jamesal1 (GitHub user); Liu catalogue K10_K14_n1028 (catalogue ID, not an authorship assertion) ([source 1](https://www.ramseygraphs.org/graph/10-14-1028-1) · [source 2](https://github.com/jamesal1/ramsey_records/blob/main/records/K10_K14_n1028.md)) | 2026-12-27 |
| R(10,15) | **1450** | [1449](graphs/R10_15_n1449.g6) | 1313 | +137 | registry 10-15-1312-1: himin397 (GitHub user), by a theorem of Xu, Xie, Exoo and Radziszowski; Leaps in Bounds certificate tree ([source 1](https://www.ramseygraphs.org/graph/10-15-1312-1) · [source 2](https://doi.org/10.37236/1788) · [source 3](https://github.com/daniel-munro/leaps-in-bounds/blob/main/certificates/ramsey/ramsey-10-15-lower-1313.yml)) | 2026-12-27 |
| R(10,16) | **1723** | [1722](graphs/R10_16_n1722.g6) | 1422 | +301 | registry 10-16-1421-1: Will Mitchell ([source 1](https://www.ramseygraphs.org/graph/10-16-1421-1)) | 2026-12-27 |
| R(10,19) | **2542** | [2541](graphs/R10_19_n2541.g6) | 2336 | +206 | Liu catalogue K10_K19_n2335 (catalogue ID, not an authorship assertion) ([source 1](https://github.com/jamesal1/ramsey_records/blob/main/records/K10_K19_n2335.md)) | 2026-12-27 |
| R(10,20) | **2815** | [2814](graphs/R10_20_n2814.g6) | 2415 | +400 | Liu catalogue K10_K20_n2414 (catalogue ID, not an authorship assertion) ([source 1](https://github.com/jamesal1/ramsey_records/blob/main/records/K10_K20_n2414.md)) | 2026-12-27 |
| R(10,21) | **3088** | [3087](graphs/R10_21_n3087.g6) | 2711 | +377 | registry 10-21-2710-1: Will Mitchell ([source 1](https://www.ramseygraphs.org/graph/10-21-2710-1)) | 2026-12-27 |
| R(10,22) | **3361** | [3360](graphs/R10_22_n3360.g6) | 2917 | +444 | registry 10-22-2916-1: Will Mitchell ([source 1](https://www.ramseygraphs.org/graph/10-22-2916-1)) | 2026-12-27 |

## Pending exhaustive check

The following replacement orders are **not** v1.1 results. Existing v1.0.1 rows, where present, retain their older graph. Neither one completed side nor some complementary slices clear the two-sided gate.

| t in R(8,t) | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Pending witness order N | 1146 | 1316 | 1448 | 1594 | 1762 | 1998 | 2164 | 2326 |

Will Mitchell's [1932](https://www.ramseygraphs.org/graph/8-22-1932-1), [2100](https://www.ramseygraphs.org/graph/8-23-2100-1) and [2268](https://www.ramseygraphs.org/graph/8-24-2268-1) vertex graphs used the project's 21-label lift. His newer [1964](https://www.ramseygraphs.org/graph/8-22-1964-1), [2132](https://www.ramseygraphs.org/graph/8-23-2132-1) and [2300](https://www.ramseygraphs.org/graph/8-24-2300-1) vertex graphs are listed on December 31. These are **his** records, not claims in the results table.

## Replay

```sh
sha256sum --strict -c MANIFEST.sha256
python3 -B verify/verify.py --v11 --jobs 2
```

The second command reads the four actual graph6 files and their adjacency matrices. It compiles the bundled C++17 backends (GCC/libstdc++ and OpenMP) and recomputes both exclusions, not a signature or a cached PASS. [Fresh run](verify/RESULTS-v1.1.txt). Without `--v11` the generic Python branch-and-bound remains available for every graph; e.g. `python3 -B verify/verify.py graphs/R4_15_n190.g6 --jobs 2`. `OPEN` means unfinished and yields a nonzero exit. [Verifier details](verify/README.md).

Each replacement also has an unconditional, two-sided `rcheck` log under `checks/<s>-<t>/v1.1/`, the input digest, and separate structural evidence. Earlier logs and graphs are retained as history. [Lean build instructions](lean/BUILD.md) · [`results.tsv`](results.tsv) for theorem names and dependencies. The numerical (4,15) and (8,16) theorems use only standard axioms; the literal file bridge for (4,15), the two other row-four bounds and the new uniform theorem use `native_decide`. All calculations and proofs are from within the project; there has been no external review.

## Licence and citation

Project materials: [Apache-2.0](LICENSE); this does not relicense third-party inputs. [Historical source terms](credits/historical-base-rights.tsv) must be read with the [corrections](credits/historical-rights-corrections.tsv); no grant is inferred where no terms were found. See [`CITATION.cff`](CITATION.cff) for version 1.1.0. DOI [10.5281/zenodo.25695017](https://doi.org/10.5281/zenodo.25695017) identifies the earlier deposit, not a newly minted DOI for this version.
