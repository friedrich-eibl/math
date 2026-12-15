# Erdős problem #1088: distinct distances in high dimension

Friedrich Eibl

Call a finite point set rainbow if its unordered pairs have pairwise distinct distances. Let f_d(n) be the least number of points in ℝ^d that guarantees a rainbow n-point subset. Erdős asked whether log f_d(n) = o(d) for every fixed n. This directory contains a proof that

    f_d(n) ≤ 2^{C_n √d}   for every fixed n and all d ≥ 1,

which answers the question affirmatively, together with the lower bound f_d(n) ≥ C(d+1, s) + 2 for s = C(n,2) − 1 and d ≥ s. Both bounds are formalized in Lean 4.

* `paper/Erdos1088.pdf` (source: `paper/Erdos1088.tex`) is the write-up. The argument was first drafted with ChatGPT. Section 7 describes the formal verification.
* `lean/` is a Lean 4 + Mathlib project that proves Theorem 1 in full: the upper bound, the `o(d)` answer to Erdős's question, and the lower bound. `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound` for all three theorems, and the sources contain no `sorry`. See `lean/README.md` for build instructions, the deviations from the paper and a file-by-file map.

The formal statements are in `lean/Erdos1088/Statement.lean`. It is the only part of the formalization that has to be checked by hand.

Problem page: https://www.erdosproblems.com/1088
