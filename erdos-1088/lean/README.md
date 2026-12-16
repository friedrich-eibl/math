# Lean 4 formalization: Erdős problem #1088

**Results checked by Lean:**

* `Erdos1088.upperBound_main : Erdos1088.UpperBoundStatement` (f_d(n) ≤ 2^{C_n √d})
* `Erdos1088.erdosQuestion_main : Erdos1088.ErdosQuestionStatement` (log₂ f_d(n) = o(d); first proved by Howe–Huffman–Kohlmeyer–Kruer with 2^{O(√d log d)})
* `Erdos1088.lowerBound_main : Erdos1088.LowerBoundStatement` (f_d(n) ≥ C(d+1, s) + 2)

```
#print axioms Erdos1088.upperBound_main
-- 'Erdos1088.upperBound_main' depends on axioms: [propext, Classical.choice, Quot.sound]
#print axioms Erdos1088.erdosQuestion_main
-- 'Erdos1088.erdosQuestion_main' depends on axioms: [propext, Classical.choice, Quot.sound]
#print axioms Erdos1088.lowerBound_main
-- 'Erdos1088.lowerBound_main' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These three are Lean's standard axioms. There is no `sorry`, `admit` or custom `axiom` anywhere in the sources.

## What is proved

The statements are in `Erdos1088/Statement.lean`. Read this file to confirm they say what you want; everything else is proof.

* `IsRainbow S` ⇔ any two pairs of distinct points of `S` at the same distance are the same unordered pair.
* `UpperBoundStatement`: for every `n` there is `C` such that for every `d ≥ 1`, every finite `X ⊆ ℝ^d` (`EuclideanSpace ℝ (Fin d)`) with `|X| ≥ 2^{C√d}` contains a rainbow subset of size `n`.
* `ErdosQuestionStatement`: for every `n` and `ε > 0` there is `d₀` such that for all `d ≥ d₀`, every `X ⊆ ℝ^d` with `|X| ≥ 2^{εd}` contains a rainbow `n`-subset.
* `LowerBoundStatement`: for `n ≥ 3` and `d ≥ s = C(n,2) − 1` there is a set of `C(d+1, s) + 1` points in `ℝ^d` with no rainbow `n`-subset.

This is Theorem 1 of `paper/Erdos1088.tex`, together with its `o(d)` corollary. The `o(d)` answer itself was first obtained by Howe, Huffman, Kohlmeyer and Kruer with `2^{O(√d log d)}`; the new content is the `√d` bound without the log factor and the extra point in the lower bound.

## Deviations from the paper

The paper numbers its results consecutively (Theorem 1, Lemma 2, Lemma 3, Theorem 4). In the Lean sources these are `lemma1`, `lemma2` and `thm3`.

None of these changes affects the `√d` exponent for fixed `n`.

* **Lemma 2 (halving), `lemma1`.** The Gaussian hyperplane rounding is replaced by an elementary argument. Random ±1 sign vectors are combined through clipped Rademacher sums, whose second and fourth moments are computed exactly, and a bootstrap `κ ↦ 64 + κ/2` gives a rounding constant of 128. The convexity argument for the bilinear bound (1) is replaced by an exchange (sorting) argument with constant 8. The variance bound becomes `v(H₀) ≤ 4096 · 2√(R+1) σ δ`.
* **Lemma 3 (gaps), `lemma2`.** The integral `F(p) = √R ∫ dt/g(t)` is replaced by a Riemann sum over a grid of mesh `Δ = cε/(2√R)` with `c = 2^{-134}`. Each gap is bounded by telescoping `1/√y` instead of the arcsine integral. This gives `F = O(|E|²)` per unit of `√R`, instead of `O(|E|)`.
* **Theorem 4 (rectangles), `thm3`.** Comparisons use a median split. Normalization produces a single-index `Q` with `Q ≤ b − a ≤ 2Q`. Confinement uses a maximal 2×2 minor (Cramer's rule, coefficients in `[−1, 1]`) and bins of width `ε/8`. Breakpoints are clamped to `[0, 2]`. The loss is `2^{O(k³ √r)}` instead of `2^{O(k² √r)}`.
* **Sections 4–5.** A row needs `3n²` frequent labels instead of `q = C(n,2)`. Covers use at most `6n²` types. The parameters `η`, `M`, `G_j` are natural numbers with slightly larger constants: `N₀ = 8P(G + n² + 1)`, `M = 4n²N₀` and `G_j = n·M^n`.
* **Dimension induction.** The bound is proved simultaneously for all finite-dimensional real inner product spaces. A set whose difference vectors span a subspace of dimension at most `d/2` is moved into that subspace and handled by the induction hypothesis.
* **Lower bound.** The flat `{Σ xᵢ = s} ⊂ ℝ^{d+1}` is identified with `ℝ^d` by an orthonormal basis of the kernel of the coordinate sum.

## Build

Requires `elan`.

```
lake exe cache get      # downloads prebuilt Mathlib
lake build
lake env lean CheckAxioms.lean
```

Pinned to Lean `v4.37.0-rc2` and Mathlib commit `bd28ba337e02cc6e270fa45a6aa4178dd1584864`.

## File map (import order)

| File | Content |
|---|---|
| Basic | `RankLE` (explicit rank factorizations), types (row or column functions), rank of sums, products and Hadamard products |
| Halves | Means, variances, halves, the bilinear bound `|uᵀBw| ≤ 8δ·ml` |
| Groth | Rademacher sums, moments, clipping, rounding constant 128 |
| Lemma1 | **Lemma 2** of the paper (`lemma1`): the half `H₀` with small entries and small variance |
| Lemma2, Lemma2b | Breakpoints, `h`, `g`, the discrete potential `F` and its bounds |
| Lemma2c | One halving step lowers `Φ` by `c/8`; the iteration |
| Lemma2d | **Lemma 3** of the paper (`lemma2`) with an explicit number of steps |
| Rect1 | Subrectangles, median, comparisons, tournaments, trimming to powers of 2 |
| Rect2 | Normalization, row basis by a maximal minor, confinement of a rank-2 matrix |
| Rect3 | One round, and **Theorem 4** of the paper (`thm3`) |
| Comb1 | Row-support lemma for bounded rank, rainbow sets, labels |
| Comb2 | **Choices between two sets** (`choices`) |
| Comb3 | Distinct representatives, greedy selection, the induction assertion, `comb_main` |
| Geom | Squared distances have rank ≤ d+2, orthogonal spans, dimension halving (`good_step`) |
| Bounds | Explicit estimates and the bound `2^{8c₆√d}` in every dimension (`good_all`) |
| Statement | The statements |
| Main | **Theorem 1** upper bound (`upperBound_main`) and the `o(d)` corollary (`erdosQuestion_main`) |
| LowerBound | **Theorem 1** lower bound (`lowerBound_main`) |
