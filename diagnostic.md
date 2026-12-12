# Follow-up defined after seeing the primary timings

The primary q=8 comparison against a checked warm start had a near tie on
the 128-vertex dense hash sample. Directions in the main design change
membership for q below 32. To separate membership and order, use the same
two fixed subsets (first and last) for q=4,8,16 on dense-128 and a control,
bipartite-128. Reverse each subset without replacing any insertion.
Measure all three checked implementations, all six orders twice per run,
12 batches per timed group, one discarded warm-up per method and cell.
Use two runs of 12 fresh processes. Summarize with the paired differences
warm minus profile in microseconds per whole batch. Keep the primary results
unchanged and label this diagnostic post hoc.
