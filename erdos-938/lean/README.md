# Lean 4 formalization: Erdős problem #938

**Results checked by Lean:**

* `Erdos938.R_bound : Erdos938.RBoundStatement` (R(X) ≪ X^{2/5})
* `Erdos938.A_bound : Erdos938.ABoundStatement` (A(X) ≪ X^{9/20})
* `Erdos938.unbounded_iff : Erdos938.UnboundedIffStatement` (A unbounded ⇔ R unbounded)
* `Erdos938.abc_bound : Erdos938.ABCBoundStatement` (abc ⇒ A(X) ≪ X^ε)

```
#print axioms Erdos938.R_bound
-- 'Erdos938.R_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
#print axioms Erdos938.A_bound
-- 'Erdos938.A_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
#print axioms Erdos938.unbounded_iff
-- 'Erdos938.unbounded_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
#print axioms Erdos938.abc_bound
-- 'Erdos938.abc_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These are Lean's standard axioms. There is no `sorry`, `admit` or custom `axiom` anywhere in the sources.

## What is proved

The statements are in `Erdos938/Statement.lean`. Read this file to confirm they say what you want; everything else is proof.

* `Powerful n` ⇔ `n > 0` and `p² ∣ n` for every prime `p ∣ n`.
* `ConsecAP x d` ⇔ `d > 0`, the numbers `x`, `x+d`, `x+2d` are powerful, and no other integer strictly between `x` and `x+2d` is powerful.
* `Reduced x d` ⇔ the only `k` with `k²` dividing all three terms and all three quotients powerful is `k = 1`.
* `A X` and `R X` count the pairs `(x, d)` with `ConsecAP x d` (and `Reduced x d` for `R`) and `x + 2d ≤ X`.
* `RBoundStatement`: there is `C` with `R X ≤ C·X^{2/5}` for all `X`.
* `ABoundStatement`: there is `C` with `A X ≤ C·X^{9/20}` for all `X`.
* `UnboundedIffStatement`: `A` is unbounded if and only if `R` is.
* `ABC` is the classical abc conjecture: for every `ρ > 0` there is `K` with `c^{1−ρ} ≤ K·rad(abc)` for coprime positive `a + b = c`. `ABCBoundStatement` says `ABC` implies: for every `ε > 0` there is `C` with `A X ≤ C·X^ε`. The conjecture is a hypothesis, not an axiom.

This is Theorem 1 (first two bounds and the equivalence) and Proposition 3 of `paper/Erdos938.tex`. Theorem 2 (the exponent 27/64), Theorem 4 (Pell gaps) and the computation of Section 7 are not formalized; the computation is checked by the two programs in `../computation`.

## Deviations from the paper

None of these changes affects the exponents.

* **Reduction.** "Reduced" is defined directly from the problem (no square factor that keeps all three terms powerful) and shown equivalent to content 1 in the unique representation `n = a²b³`, `b` squarefree (`reduced_iff`).
* **Spacing lemma.** The real-number argument is replaced by the integer identities `L(2P₁+P₀+P₂) = 2(α−β)` and `(α−β)(α+β) = E²`, which force `L` to be an even integer with `L² < 4`, hence `0`. The bucket is the integer `⌊2d·⌊√M⌋/m⌋`, which takes fewer than 7 values.
* **Counting.** Sums over squarefree `b` are bounded by telescoping Bernoulli inequalities instead of integrals, and Rankin's trick bounds the number of triples with small product. The explicit constant is `70000·M^{2/5}` per dyadic block `[M, 2M)` with `M ≥ 36`.
* **abc corollary.** Lean takes `ρ = ε/45`, and the dyadic blocks up to `X` are summed with an explicit `log₂ X` count, absorbed into `X^ε`.

## Build

Requires `elan`.

```
lake exe cache get      # downloads prebuilt Mathlib
lake build
lake env lean CheckAxioms.lean
```

Pinned to Lean `v4.37.0-rc2` and Mathlib commit `bd28ba337e02cc6e270fa45a6aa4178dd1584864`. A clean build takes about a minute after the Mathlib cache is downloaded.

## File map (import order)

| File | Content |
|---|---|
| Statement | The definitions and statements |
| Basic | Powerful numbers, the unique representation `a²b³` (`ra`, `rb`), division by squares |
| Consec | Step bound `d ≤ 2⌊√(m−1)⌋+1`, content and reduction (`reduced_iff`, `reduce`) |
| Spacing | **Spacing lemma** (`spacing`): same `b`'s, content and bucket force the same progression |
| Sums | Bernoulli and tail bounds for `Σ b^{-s}`, Rankin's trick, counting rationals with bounded denominators |
| Block | Dyadic blocks; tail, pair and small parts (`card_tail`, `card_pair`, `card_small`) |
| Main | **Theorem 1**: `R_bound`, `A_bound`, `unbounded_iff` |
| ABC | Radicals and **Proposition 3** (`abc_bound`) |
