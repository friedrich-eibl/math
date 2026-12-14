# Erdős problem #452: a lower bound

Friedrich Eibl

Let H(x) be the largest number of consecutive integers in [x, 2x] each having more than log log n distinct prime factors. This directory contains a proof that

    H(x) ≥ (1/32768) · log x · log log log x / (log log x)²   for all large x,

together with a complete Lean 4 formalization.

* `paper/LowerBound452.pdf` (source: `paper/LowerBound452.tex`) is the write-up.
* `lean/` is a Lean 4 + Mathlib project that proves the theorem in full, including the averaging lemma (Lemma 2). `#print axioms Erdos452.lowerBound_main` reports only `propext`, `Classical.choice` and `Quot.sound`, and the sources contain no `sorry`. See `lean/README.md` for build instructions and a file-by-file map.

The formal statement is `lean/Erdos452/Statement.lean`. It is the only part of the formalization that has to be checked by hand.

Problem page: https://www.erdosproblems.com/452
