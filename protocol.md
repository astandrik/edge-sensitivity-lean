# Measurement protocol fixed before the two recorded runs

Objective: single fresh undirected edge insertions, base graph and distinct terminals fixed.
Each query is answered against that base, with no accumulation of changes.
Report absolute wall times per *entire batch* and paired differences including setup.

- Four orders: 16, 32, 64, 128. Path; two cycles joined by one edge;
  two cliques joined by one edge; balanced complete bipartite graph;
  two hash-selected edge sets with 2n and floor(n(n−1)/8) edges.
  Terminals are 0 and n−1. See fixtures.py for exact definitions.
- Each bank contains the terminal edge followed by the first 31 other missing
  edges in the stated SHA-256 order. Batch sizes 1, 2, 4, 8, 16, 32 use prefixes
  from either end. Every method gets the same ordered batch within each comparison.
- Six modes: cold (checked full recomputation), warm (checked update reusing
  a single base flow), profile (checked preparation plus queries), raw (unchecked full),
  reused (unchecked update reusing the base flow), lookup (queries only).
  Raw modes omit proof checks in the timed loop. Validate outside the timer.
  Never compare lookup alone as if it included preparation.
- Primary comparison: profile vs cold and warm, all 144 workload cells. Include
  the two unchecked baselines as controls and report any crossover descriptively.
  Do not choose the most favorable size or family after observing the runs.
- Two runs with 12 fresh processes per run. Each session includes all cells, ordered
  by SHA-256. Alternate the direction. Each method occupies every position once
  per direction per run (balanced Williams rotation). A discarded one-batch warm-up
  immediately precedes each timed group. A separate calibration chooses a fixed
  count per workload and method to target 3 ms, with a cap of 250,000 repetitions.
  All repetitions in a group are averaged, not treated as independent.
- Native Lean executable, one worker. IO.monoNanosNow brackets the repeated
  in-memory batches including answer checksumming. The scripts log end-to-end
  process time separately. Graph parsing, fixture construction, calibration,
  compilation and independent validation are outside the timed interval.
- Compare medians of session means, paired within the same process, and report
  the interquartile range or sign count. Use two separate runs and distinguish
  calendar/run variability from the variation across the fixed graph families.
- Stop on any wrong answer, failed certificate or checksum mismatch. Keep all
  completed valid sessions and do not trim timing outliers. Developer pilot data
  from before the final checker and index representation are excluded.
