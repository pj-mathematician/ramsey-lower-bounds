# Check logs, one folder per cell

Each folder `checks/<s>-<t>/` belongs to the graph `graphs/R<s>_<t>_n<N>.g6`. The logs were written in the team's working repository; paths inside them (`work/...`, `out/...`, `publish/ramsey-v1/<s>-<t>/graph.g6`, `research/...`) refer to that repository. Every log names the SHA-256 of the graph it checked; it equals the SHA-256 of the file in `graphs/` (column `graph_sha256` of `../results.tsv`, and `../MANIFEST.sha256`).

| File | What it is |
|---|---|
| `check-lead.log` | Check 1: the lead's exact program `rcheck` (`../verify/rcheck.c`) run on the graph, with the comparison of the graph6 file and the 0/1 matrix, and the re-test of the reviewer's two attaining sets (a clique of size s − 1, an independent set of size t − 1). For 35 cells this run had a 45-second limit and ends `NOT COMPLETED`. |
| `check-lead-long.log` | Check 1 again with more threads and time, where it was needed (R(4,16)..R(4,20), R(5,17), R(5,18), R(7,13), R(7,14)). |
| `check-reviewer.json` | Check 2: the reviewer's record for the same SHA-256: the name and hash of the archived certificate of her own program, and the two attaining sets. |
| `independent-structural-check.log` | Check 2, extra record for six cells (R(9,20), R(10,16), R(10,19)..R(10,22)): the reviewer's binding of archived searches (for example a K_9 search in each vertex neighbourhood after the label shift) and of the blue-side proof to this graph; it says which parts were rerun and which receipts were reused. |
| `check-orchestrator.log` | Check 3: output of `../verify/orchestrator_mc.py` (present for R(4,13), R(4,14), R(4,15), R(5,17), R(6,14); for the last two only the clique side finished). |
| `statement.lean` | the Lean statement of the cell (an extract; the buildable sources are in `../lean/`). |
| `axioms.log` | the axioms the Lean theorem depends on, from a passing build. |
| `formal-check.log` | the reviewer's comparison, pair by pair, of the graph inside the Lean theorem with this graph file, and the build receipt it refers to. |
| `pending-source/` | R(10,16), R(10,19)..R(10,22) only: the private build's axiom report and exit code, the hashes of that build's files, and a status note. These cells have no shared-build receipt yet. |

No cell has a reviewer signature yet (review in progress).
