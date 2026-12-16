# Erdős problem #938: progressions of consecutive powerful numbers

Friedrich Eibl

Erdős asked whether there are only finitely many three-term arithmetic progressions of consecutive powerful numbers. Let A(X) count such progressions with last term at most X, and let R(X) count the reduced ones (those not obtained from a smaller progression by multiplying by a square). This directory proves

    R(X) ≪ X^{2/5},   A(X) ≪ X^{9/20},   A(X) ≪ X^{27/64+ε},

that A is unbounded if and only if R is, and that the abc conjecture implies A(X) ≪ X^ε. It also excludes obstructions of a restricted shape (S-unit multiples of perfect powers) from the gaps of a Pell family of candidate progressions, and extends the list of known examples to 643 triples in 40 rational scaling classes below 10³⁶, with certificates.

* `paper/Erdos938.pdf` (source: `paper/Erdos938.tex`) is the write-up. The argument was first drafted with ChatGPT. Section 8 describes the formal verification.
* `lean/` is a Lean 4 + Mathlib project that proves the new elementary results: R(X) ≪ X^{2/5}, A(X) ≪ X^{9/20}, the unboundedness equivalence, and the abc corollary with abc taken as an explicit hypothesis. `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound`, and the sources contain no `sorry`. See `lean/README.md`.
* `computation/` holds the certificates and the two independent checkers for Section 7 (`./verify.sh`, about 40 seconds; expected output in `verified.log`).

The 27/64 bound and the Pell theorem rely on Matveev's linear forms bound and the Subspace Theorem and are not formalized. Earlier computational work on this problem, in particular I. R. Andrei's exhaustive search to 10²³, is cited in the paper.

The formal statements are in `lean/Erdos938/Statement.lean`. It is the only part of the formalization that has to be checked by hand.

Problem page: https://www.erdosproblems.com/938
