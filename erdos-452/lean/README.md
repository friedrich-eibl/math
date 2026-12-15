# Lean 4 formalization: lower bound for Erdős problem #452

**Result checked by Lean:** `Erdos452.lowerBound_main : Erdos452.LowerBoundStatement`

```
#print axioms Erdos452.lowerBound_main
-- 'Erdos452.lowerBound_main' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These three are Lean's standard axioms. There is no `sorry`, `admit` or custom `axiom` anywhere in the sources.

## What is proved

The statement is in `Erdos452/Statement.lean`. Read this file to confirm it says what you want; everything else is proof.

* `ω n` = number of distinct prime factors of `n`.
* `Good n` ⇔ `log log n < ω n` (natural logarithms, as in the problem).
* `IsRun x h` ⇔ there is `n` with `x ≤ n+1`, `n+h ≤ 2x`, and `n+1, …, n+h` all `Good`.
* `LowerBoundStatement`: there is `x₀` such that for all `x ≥ x₀` there is a run with
  `h ≥ (1/32768) · log x · log log log x / (log log x)²`.

This is Theorem 1 of `LowerBound452.tex`.

## Deviations from the paper

* The prime ranges are `P_j = primes in (Y_j, 4Y_j]` instead of `(Y_j, 2Y_j]`. This lets the prime supply follow from Mathlib's Chebyshev bound, and no estimate in the paper depends on the factor 2.
* The paper's `O(·)` and "for large t" steps are made explicit. The formal proof uses `t ≥ 2^150` (so `s = ⌊log₂(t+1)⌋ ≥ 150`). It also uses explicit constants, such as the per-prime Fourier mass bound `L_p ≤ 2^{b_j + 3s + 19}` and `8·b_{J-1} ≤ t+1`.
* The small/large split for active sets is at `|S| < m` versus `|S| ≥ m`, not at `2m`. The cut index is the largest `j` with `|S ∩ P_{≥j}| ≥ m`.

## Build

Requires `elan`.

```
lake exe cache get      # downloads prebuilt Mathlib
lake build
lake env lean CheckAxioms.lean
```

A clean `lake build` completes all jobs, and each module's build trace stays a few KB.
If you see `Stack overflow detected. Aborting.` from Lake, make sure `lakefile.toml` contains
`allowNonModules = true` (see the comment there), then delete `.lake/build` and rebuild.

Pinned to Lean `v4.37.0-rc2` and Mathlib commit `bd28ba337e02cc6e270fa45a6aa4178dd1584864`.

## File map (import order)

| File | Content |
|---|---|
| Statement | Definitions of ω, Good, IsRun, the theorem statement |
| Skeleton | Parameters t, s, J, m, M, h, b_j, Y_j, P_j; the polynomial `∑ D_u Z^u` |
| R1–R4 | Basic facts: disjoint ranges, weights, `D_0 = C b^M`, evaluation at Z=1 |
| S1, S2 | Prime supply (Chebyshev), `m·2^{b_j} ≤ |P_j|` |
| R5 | Reduction (§4): Lemma 2 ⇒ a choice of n, T with every n+i hit by ≥ t+1 selected primes |
| T1–T3 | Scale of x, `good_of_count`, size of h |
| F1–F3 | e(u), distance to ℤ, geometric sums, Fourier coefficients `c_p(a)` and their ℓ¹ bound |
| F4, F5 | Coefficient formula, triangle inequality, averaging over T (κ(S)) |
| F6–F8 | κ ratio bound `κ(A∪B)·2^{b_j|B|} ≤ κ(A)`, mass bound |
| F9 | Denominators: `dist(∑ δ_p/p, ℤ) ≥ 1/∏p` |
| F10–F13 | Active configurations, Fourier expansion of `G_S(n)`, spacing lemma, splitting over A∪B |
| F14 | Cut index for large active sets |
| F15–F18 | Reduction to configurations, small-set bound, upper-group spacing bound, large-set bound |
| F19–F21 | Numerical estimates |
| F22 | **Lemma 2** (`averaging'`) |
| Main | **Theorem 1** (`lowerBound_main`) |
