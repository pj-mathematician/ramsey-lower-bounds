# Base graphs first

The released and proposed witnesses are different graphs. The table identifies the base in each distributed graph, separately from the base used for each proposed replacement. “Whole” concerns the triangle-free base, not the lift or its additional vertices. [Historical base provenance](credits/historical-base-provenance.tsv) records the earlier comparisons.

| Cell | Base in the distributed graph | Base in the replacement | Registry attribution |
|---|---|---|---|
| 8-16 | Whole published base, in the construction’s vertex order. | Released: whole [3-11-46-1](https://www.ramseygraphs.org/graph/3-11-46-1) | G. Exoo |
| 8-17 | Whole published base, in the construction’s vertex order. | Pending: whole [3-12-52-1](https://www.ramseygraphs.org/graph/3-12-52-1) | M. Kolodyazhny |
| 8-18 | Whole published base, in the construction’s vertex order. | Pending: whole [3-13-60-1](https://www.ramseygraphs.org/graph/3-13-60-1) | A. Nagda, P. Raghavan, A. Thakurta |
| 8-19 | No distributed graph for this cell. | Pending: whole [3-14-66-1](https://www.ramseygraphs.org/graph/3-14-66-1) | M. Kolodyazhny |
| 8-20 | Whole published base, in the construction’s vertex order. | Pending: whole [3-15-73-1](https://www.ramseygraphs.org/graph/3-15-73-1) | M. Kolodyazhny |
| 8-21 | Whole published base, in the construction’s vertex order. | Pending: whole [3-16-81-1](https://www.ramseygraphs.org/graph/3-16-81-1) | G. Exoo |
| 8-22 | The 89-point base has a certified common induced part of at least 84 points with 3-17-92-1, not the whole 92-point graph. The recorded start used 88 points. | Pending: whole [3-17-92-1](https://www.ramseygraphs.org/graph/3-17-92-1) | Google Research (repository batch of 2026-10-22, no paper) |
| 8-23 | No distributed graph for this cell. | Pending: whole [3-18-100-1](https://www.ramseygraphs.org/graph/3-18-100-1) | R. Galyavin |
| 8-24 | No distributed graph for this cell. | Pending: whole [3-19-108-1](https://www.ramseygraphs.org/graph/3-19-108-1) | jamesal1 (GitHub user) |

For (8,23), R. Galyavin [reports](https://doi.org/10.5281/zenodo.24285935) starting from the 99-vertex witness of A. Nagda, P. Raghavan and A. Thakurta. We do not claim all 99 vertices were retained unchanged. Crediting the base does not transfer its licence to every component. `SOURCE-NOTICES.tsv` distinguishes graph data, source addresses and terms located for individual components. In particular, no grant is inferred for sources with no terms found; this packet does not assign a blanket licence.

J. A. Liu supplied the ordered-lift framework. The graph **within** a 21-label block occurs on each of the seven subgroup cosets in the published 147-vertex witness [4-14-147-1](https://www.ramseygraphs.org/graph/4-14-147-1) of A. Nagda, P. Raghavan and A. Thakurta; we claim no independent discovery of that block. This project supplied the vertex orders used here, the single vertices, and the 24 additional label vertices with their attachment rules. No general novelty of those additions is asserted.

Will Mitchell (`willmitchell`) credits this project's 21-label lift in [8-22-1932-1](https://www.ramseygraphs.org/graph/8-22-1932-1), [8-23-2100-1](https://www.ramseygraphs.org/graph/8-23-2100-1), and [8-24-2268-1](https://www.ramseygraphs.org/graph/8-24-2268-1). On December 28 these were the registry bounds 1933, 2101 and 2269. The superseding December 31 records at (8,22..24) are linked in the current README. At (8,19), [8-19-1428-1](https://www.ramseygraphs.org/graph/8-19-1428-1) is credited to C. J. Beisel. Comparisons of graph files and reported methods do not establish chronology or ancestry.

**Checking the common part at (8,22).** The following pairs `b:v` use zero-based numbering. For every pair of entries, compare adjacency between vertices `21*b` in the released `graphs/R8_22_n1869.g6` with adjacency between the corresponding vertices `v` in registry graph `3-17-92-1` (registry `graph6` field followed by a newline, SHA-256 `1775a3ef9155b4be3dae202203f17ed4c17309bd0e9c135c2631c8a0c711413b`). Both edges and nonedges agree. The list supports the stated lower bound on the size of the common part; it is not a maximum or a map of the whole base.

`0:4, 1:64, 2:53, 4:76, 5:85, 6:91, 7:18, 8:77, 9:19, 10:41, 11:1, 12:20, 13:43, 15:11, 17:21, 18:48, 19:71, 20:79, 21:70, 22:50, 23:22, 24:7, 25:82, 26:27, 27:8, 28:84, 29:14, 30:52, 31:42, 32:54, 33:56, 34:10, 35:16, 36:31, 37:39, 38:33, 39:3, 40:62, 41:35, 42:45, 43:65, 44:37, 45:24, 46:73, 47:67, 48:2, 49:13, 50:5, 51:75, 52:86, 53:44, 54:47, 55:6, 56:88, 57:66, 58:26, 59:60, 60:55, 61:68, 63:34, 64:57, 65:90, 66:28, 67:59, 68:89, 69:61, 70:78, 72:30, 73:49, 74:32, 75:36, 76:17, 77:38, 78:83, 79:80, 80:15, 81:72, 82:51, 83:12, 84:23, 85:40, 86:46, 87:87, 88:74`
