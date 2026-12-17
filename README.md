# When Does One Edge Improve Connectivity?

Sharp limits of cut information and verified queries in Lean 4  
Anton Standrik · AI Track draft 2 · 12 December 2026

[Read the alphaXiv preprint (v2)](https://www.alphaxiv.org/abs/2612.edge-sensitivity-lean) for
*Exactly n − 4 Auxiliary Bits for One Missing Cut Family*. The PDF attachment
`OneCut-v2-source.zip` contains the new proof. It reuses six Lean modules from
[the original project](https://github.com/astandrik/edge-sensitivity-lean/tree/010a500f9bba621ea34c90ea571fcd0d0d777e0a).

The [OneCut v2 archive on Zenodo (DOI 10.5281/zenodo.25319765)](https://doi.org/10.5281/zenodo.25319765)
contains the new Lean proof and the earlier proof and benchmark project
described below. Start with `ARCHIVE.md` in the ZIP. [BibTeX](papers.bib)
has separate entries for the software and the [preprint](https://doi.org/10.83249/kqrv-m232).

For a fixed pair of distinct terminals s and t in a simple undirected graph,
the index predicts the exact local edge connectivity after **one** new edge.
Every query refers to the same original graph. Applying the answers as a
sequence of permanent updates would be incorrect.

## What information is needed?

Take four distinct vertices s,t,x,y of a finite simple undirected graph.
The query is the missing edge xy. Fix the old s–t minimum cut value k ≥ 1.
Two inputs must have the same labels and observed data. Their updated values
must be k+1 and k. The smallest possible number of vertices is as follows.

| Old data required to coincide | k = 1 | k = 2 | k ≥ 3 |
|---|---:|---:|---:|
| All pairwise cut values | 4 | 5 | k+3 |
| All values and the degree at each label | 5 | 6 | k+3 |
| Also one common minimum partition for every pair | impossible | 6 | k+3 |
| Also a common rooted minimal Gomory–Hu tree | impossible | 6 | k+3 |

The last row fixes one shared weighted labelled tree rooted at s. It
represents cuts under the usual path-minimum rule, and for each v other
than s it records the least v-side of a minimum v–s cut. See
[Abboud et al., Definition 6.5](https://arxiv.org/pdf/2507.20354#page=39).
The examples do not assert identical families of all possible trees or
identical trees for every root. The input labels matter. The two examples
with a shared tree differ by swapping labels 2 and 5, while the query stays
at labels 2 and 3. For k ≥ 4 both inputs have minimum degree at least two.

The Lean theorem `CutUpdate.Hu.hierarchy` checks all the rows.
`Hu.Admits` has the additional restriction that the shared tree is a
double star. The unrestricted lower bound uses only the degrees and the
old s–t value for k ≥ 2. At k = 1, `Hu.Shared.level_two` only needs one common
minimum partition of matching value per pair. Every common cut-equivalent
tree supplies such partitions. Thus the same orders apply without a shape
restriction.

### Sources and some useful declarations

All names below have prefix `CutUpdate.Hu`.

| File | Result |
|---|---|
| `Rooted.lean` | `Star.certify`, `Star.query_path` prove the path minimum statement including ties. `point_degree` identifies singleton cost with mathlib degree. |
| `Tree.lean` | `Star.isTree` uses `SimpleGraph.IsTree`. `Star.fundamental` computes both real components after edge deletion. `Star.edge_property` checks minimum cuts from either end. `Star.nearest_root` proves inclusion-minimality towards the root. |
| `Bridge.lean` | `Shared.level_two` transfers the level-two answer even without compatibility among the chosen minimum cuts. |
| `Seeds.lean` | Three finite pairs and checks of all source sides by kernel reduction. |
| `Extend.lean` | `Data.grow_ready` adds any number of independent two-edge paths, with no change in the distinguished response difference. |
| `Five.lean` | `Five.five_rule` reduces the five-vertex question to three degree tests. `Five.lower_two` excludes order five. |
| `Sharp.lean` | `common_tree` constructs the joint graph and actual tree witnesses. `lower` proves the corresponding lower bounds without a tree assumption. |
| `Hierarchy.lean` | `path_pair`, `lower_one`, `numerical_order` and `hierarchy` combine the cases. |

For a different Lean development of general Gomory–Hu construction see
[Cslib Frontier](https://github.com/cslib-community/cslib-frontier/blob/342c113262d5a05cea403bfba744584eca3edf74/CslibFrontier/Algorithms/Lean/GomoryHu/Construction.lean#L264).
This artifact imports pinned mathlib and its standard dependencies.
The tree arguments here are specialized to the constructed double stars.

### Independent checks of the strengthened theorem

After building, run `lake env lean --run Instances.lean` to print the
witnesses for k = 2 through 12 from their Lean definitions. Each case lists
k, n, s, t, x, y. G and H rows are graph edges. T rows give child, parent,
weight and subtree bit mask. Nodes 0,1,2,3,4,5,6 correspond to s,t,x,y,a,w,b
where present. Further labels name the added paths.

`lake env python3 -B check_hierarchy.py` compares these against an independent
construction, enumerates all unordered cuts, and compares values, extreme
sides and insertions against Python Dinic and the native executable. It also
checks every parent chain, fundamental split, path minimum and nearest side
for the root, including tie handling. The 22 graphs yield 65,514 unordered
bipartitions, 1,110 profiles and 200 tree splits. These are sample sizes for
the independent check. The theorems quantify over all positive k.

Three negative controls must fail for specific reasons. The last takes
G at k = 3 and moves vertex w in the tree from parent s to parent t. All
fundamental cut costs and all path minima remain correct. The t-side now
contains t,y,w, although the smaller minimum side consists of t,y. This
tests the extra requirement of a *rooted minimal* tree.

The script separately checks all 32 four-vertex and 512 five-vertex graphs
with a fixed absent edge and four fixed labels. For five vertices, 168
graphs have old value two, and 10 of those improve. Results are in
`results/hierarchy.json`. To save a fresh copy without overwriting the
original, pass `--record new-hierarchy.json`.

## Original value-only example

Even a table containing all old pairwise minimum cut **values** is insufficient.
For any k ≥ 1, start with edge st and k−1 two-edge paths between s and t with
distinct internal vertices. Add two leaves x,y. In graph G attach them to s,t,
respectively. In H attach both to s. Old values agree for every labelled pair.
Only in G does adding the missing edge xy raise the terminal value from k to k+1.

These graphs have k+3 vertices. In a simple graph an improvement from k to k+1
on fewer vertices would force s and t to be adjacent to every other vertex
after insertion. If the new edge avoids s and t, the same was already true
beforehand, giving k+1 edge-disjoint paths. Thus the example is smallest with
four distinct special vertices. The claim concerns a numeric table, with no
chosen cut partitions or other information about the original graph.

The original three-case test with level k+1 substituted throughout can still
be useful. Conditional on it returning true, the new level k+1 is attained
exactly when the old level k holds. The graph G above is a false negative for
the three-case test at every level above one.

## Check the archive

Use a POSIX shell, Git, [elan](https://lean-lang.org/install/), a C toolchain
supported by Lean and Python 3.9 or later with the standard library.
The project pins Lean 4.33.1 and upstream mathlib
[`0df444a360eaa60ab8c11dca51a86af692955474`](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474).
Run these commands from the extracted directory beside `lean-toolchain`.

```sh
shasum -a 256 -c SHA256SUMS
sh cache.sh
sh verify.sh
```

On Linux use `sha256sum -c SHA256SUMS` if needed. The external dependencies
and Lean toolchain require network access when missing. The cache step obtains
prebuilt mathlib dependencies and may be skipped if they are already built.
Do not update the manifest. No source from a pending mathlib PR is required.

The verifier builds the proof modules and a native executable, checks the
literal contracts and axiom lists, runs Lean's kernel replay tool, validates
the native results independently, and recomputes all numerical summaries from
the archived records. The checks do not rerun timed trials.
`sh verify.sh --quick` limits only the exhaustive graph check to five vertices.
Use the default for the full check through six.

## Try it

```sh
.lake/build/bin/Measure --case path 4 0 3 3 0 1 1 2 2 3 0 3 0 2
```

Expected output

```text
path 1 1 7 2 1
```

The example is the path 0–1–2–3 with terminals 0 and 3. Its minimum cut size
is 1. The least source side has mask 1 and the greatest has mask 7 (bit i
represents vertex i). Adding 0–3 raises connectivity to 2. Adding 0–2 to
the original path leaves it at 1. These are independent alternatives.

A case has a single-word label, n, s, t, the number of old edges m, then m
endpoint pairs and an arbitrary list of query pairs. Use space separators,
vertices in 0 through n−1, increasing endpoints per edge and no repeated
edges anywhere on the line. The order of old edges is free. The small
reference mode `--case` checks all cuts and is limited to 12 vertices.
For larger inputs use one job per line (driver limit 1,024 vertices).

```sh
printf 'alt 4 0 3 3 0 1 1 2 2 3 0 3 0 2\n' | .lake/build/bin/Measure --verify
```

The validation modes reject a failed fast certificate so that fallback
cannot conceal a rejected proposal in the measurements.

## What is proved

The original motivation was [mathlib proposal #46654](https://github.com/leanprover-community/mathlib4/pull/46654).
The ordinary three-case reachability formula has a Lean precedent in
[ATLAS](https://github.com/facebookresearch/atlas-lean/blob/92c83b91552f3472cc7b99b2d1548b2217b36d0d/CSLibExt/Algorithms/Lean/DataStructures/UnionFind/ConnectedComponents.lean#L38).
For higher thresholds the key is a cut condition. The two-core sensitivity
criterion is classical, see [Baswana, Gupta and Knollmann, Lemma 15](https://drops.dagstuhl.de/storage/00lipics/lipics-vol173-esa2020/LIPIcs.ESA.2020.12/LIPIcs.ESA.2020.12.pdf#page=7).
The contribution here is the checked implementation and its interface with
[mathlib's deletion predicate](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Combinatorics/SimpleGraph/Connectivity/EdgeConnectivity.lean#L35).

All results are in `CutUpdate`. The finite implementation takes an edge list
on `Fin n` with no duplicate undirected edges (`Unique`). Its terminals must
be distinct. Edges have unit capacity. Isolated vertices are allowed.

| Modules | Main declarations | Contract |
|---|---|---|
| `CutRule.lean` | `cut_characterization`, `insert_threshold` | For any simple graph, even infinite, and natural k, characterize the new threshold k+1 by the old threshold and every size-k cut |
| `EdgeLimit.lean` | `positive_iff`, `order_bound` | When the three-case test is positive, classify its errors. Prove the k+3 lower bound away from the terminals |
| `Twins.lean` | `Twins.same_table`, `Twins.after_iff`, `Twins.sharp` | Matching graphs for every k ≥ 1 and equality of all original pairwise threshold answers |
| `EdgeCore.lean`, `Cuts.lean`, `Profile.lean` | `threshold`, `Spec.cross_iff`, `exhaustive_spec` | List representation, extreme sides, exact exhaustive fallback via submodularity |
| `Check.lean`, `Certificate.lean` | `accept_sound`, `prepare_spec`, `checkedValue_iff` | An accepted flow and ranked residual parents force the extreme sides. One cut suffices for the value |
| `FastCheck.lean`, `FastProof.lean` | `fastAccept_eq`, `fastValueOK_eq`, `checkedIndex_spec` | Array checker equals the specification for every witness. The index stores two Boolean vectors and a value |
| `Solver.lean`, `Sensitivity.lean` | `query_correct`, `safeQuery_correct`, `methods_agree`, `verifyOnly_correct`, `arbitrary_query` | Verified answers, agreement with checked full/warm recomputation and protection against bad proposals |
| `Controls.lean`, `Audit.lean` | `Controls.false_positive`, `Controls.false_negative`, literal contracts and negative tests | Both directions of the naive rule fail. A correct value alone cannot certify sensitivity |

For fresh non-loop edges use `(build E s t).ask x y`. Its query site makes
at most four vector probes and a unit increment. For an edge that may
already exist or be a loop, use `safeQuery E (build E s t).view x y`, which
also tests membership. The latter can scan the edge list.

The breadth-first augmentation code proposes a flow. Lean verifies the
consumer for **arbitrary witnesses**. There is no theorem asserting that
the producer always succeeds or completes within a particular time bound.
`verifyOnly` returns `none` on rejection. `checkedIndex` and the checked
value functions use a verified exhaustive fallback, exponential in n.
Callers handling untrusted certificates at large n should prefer the strict
interface. The timing driver, parser, compiler, host clocks, Python reference
calculations and timing claims lie outside the formal proof.

## Independent tests

- `exhaustive.py` compares the native code with deletion dynamic programming
  and enumeration of all source sides of edge cuts. The default covers every labelled
  simple graph on 2–6 vertices, every unordered distinct terminal pair and
  every missing non-loop edge. The native run also tests reversed queries,
  repeated-edge and loop no-ops, both extreme sides and the exhaustive reference implementation.
- `check_twins.py` verifies both graphs for every k from 1 to 16. The native
  executable and Python Dinic agree on the original value and both extreme
  sides for each terminal pair, and on the answer after adding xy. The script
  compares the whole original value table and the distinguished query.
- `reference.py` recomputes each larger example using Python Dinic flows.
  Its output is compared with the archived sorted fixtures by `check_data.py`.
- `Audit.lean` and `Controls.lean` supply 61 explicit contracts and 27 uses of
  `decide +kernel`, including malformed certificates. `check_lean.py` checks
  the theorem names and excludes unexpected axiom dependencies. `leanchecker`
  is a second pass by the same kernel.

Expected full totals are 33,866 graphs, 502,170 base profiles and 3,738,789
insertions. Exactly 1,373,985 increase the value. The deliberately naive
level-2 rule has 105,310 false positives and 192,642 false negatives.
The larger timing suite has 24 graphs and 768 distinct insertion requests.
The separate construction test covers 2,272 profiles on 16 graph pairs.

## Reproduce the timing study

The benchmark algorithms and timed workloads are unchanged from the first draft.
The archived timings were collected before the new structural proofs. The
verifier recomputes the statistics from the same raw records. After the build,
run the following in a new results directory. The scripts
never replace the included observations.

```sh
export LEAN_NUM_THREADS=1
python3 -B benchmark.py --out my-run
python3 -B summarize.py my-run --write
python3 -B order_check.py my-run --measure
```

On the measurement machine the Python driver was run with nice level 10.
The native executable inherits that scheduling priority. Measurements vary
with the machine and other work. To audit the supplied data without timing,
run `python3 -B summarize.py` and `python3 -B order_check.py`.
See [protocol.md](protocol.md) for the primary design and
[diagnostic.md](diagnostic.md) for the separate, post-hoc order check.

Each timed unit is an entire batch of independent queries on a graph
already parsed into a Lean edge list. All listed methods consume answers via
the same checksum. Parsing, process startup, compilation and the independent
preflight are outside the group timer. The `lookup` diagnostic alone excludes
the construction of its index. Warm starts build the old flow once per batch,
then reuse that immutable state for each query. The checked warm implementation
validates each resulting flow and cut, so it needs no assumption about the
initial state.

| Record | Meaning |
|---|---|
| `results/environment.json` | Version and architecture, measured-source hashes, start/end UTC, session wall times and load |
| `results/fixtures.json` | Exact graph digests, query banks, terminal masks and answers. `fixtures.py` regenerates every edge |
| `results/exhaustive.csv` | Exhaustive totals by n |
| `results/calibration.csv` | Separate pilot groups and fixed repetition counts |
| `results/run1.csv`, `results/run2.csv` | 20,736 timed groups. Divide elapsed nanoseconds by repetitions to obtain ns per batch |
| `results/cells.csv` | Per-run medians and quartiles in microseconds, paired ratios, differences and signs |
| `results/summary.csv` | Graphs with positive paired median differences, by batch size |
| `results/order-check.csv`, `results/order-check.json` | Separate reversal diagnostic and execution metadata |

Method codes are `profile` (prepare and query), `cold` (checked recomputation),
`warm` (checked flow reuse), `raw` (unchecked recomputation), `reused`
(unchecked flow reuse), and `lookup` (queries alone). For the primary run,
`f` and `r` denote prefixes taken from opposite ends of a 32-query bank.
They differ in membership below 32. The diagnostic holds membership fixed.
A positive difference means that the baseline took longer than the index.
No timings are used as evidence for logical correctness.

