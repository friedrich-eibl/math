import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Erdős problem 452: statement of the lower bound

`ω n` is the number of distinct prime divisors of `n`.
`IsRun x h` says that some `h` consecutive integers `n+1, …, n+h` lie in `[x, 2x]`
and each of them satisfies `ω(k) > log log k`.

The target theorem (`Erdos452.lowerBound_main` in `Main.lean`) is:
there is `x₀` such that for all `x ≥ x₀` there is a run of length
`h ≥ c · log x · log log log x / (log log x)^2`, with `c = 1/32768`.
-/

open Real

namespace Erdos452

/-- Number of distinct prime factors. -/
def ω (n : ℕ) : ℕ := n.primeFactors.card

/-- `n` has more than `log log n` distinct prime factors. -/
def Good (n : ℕ) : Prop := (Real.log (Real.log n)) < (ω n : ℝ)

/-- There are `h` consecutive good integers `n+1, …, n+h` inside `[x, 2x]`. -/
def IsRun (x : ℝ) (h : ℕ) : Prop :=
  ∃ n : ℕ, x ≤ (n : ℝ) + 1 ∧ (n : ℝ) + h ≤ 2 * x ∧ ∀ i, 1 ≤ i → i ≤ h → Good (n + i)

/-- The lower bound claimed in `LowerBound452.tex`, Theorem 1. -/
def LowerBoundStatement : Prop :=
  ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∃ h : ℕ, IsRun x h ∧
    (1 / 32768 : ℝ) * (Real.log x * Real.log (Real.log (Real.log x)))
      / (Real.log (Real.log x)) ^ 2 ≤ h

end Erdos452
