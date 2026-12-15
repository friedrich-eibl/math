import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Sym.Sym2

/-!
# Erdős problem #1088: the statements

Read this file to confirm that the statements say what you want; everything else is proof.

A finite point set is *rainbow* if its unordered pairs have pairwise distinct distances.
Let `f_d(n)` be the least number of points in `ℝ^d` guaranteeing a rainbow `n`-point subset.
Erdős asked whether `log f_d(n) = o(d)` for every fixed `n`.
-/

namespace Erdos1088

/-- `S` is rainbow: two pairs of distinct points at the same distance are the same pair. -/
def IsRainbow {V : Type*} [PseudoMetricSpace V] (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ u ∈ S, ∀ v ∈ S, x ≠ y → u ≠ v → dist x y = dist u v → s(x, y) = s(u, v)

/-- **Main theorem** (`f_d(n) ≤ 2^{C_n √d}`): for every `n` there is a constant `C` such that,
in every dimension `d ≥ 1`, every set of at least `2^{C √d}` points of `ℝ^d` contains a rainbow
`n`-point subset. -/
def UpperBoundStatement : Prop :=
  ∀ n : ℕ, ∃ C : ℝ, ∀ d : ℕ, 1 ≤ d → ∀ X : Finset (EuclideanSpace ℝ (Fin d)),
    (2 : ℝ) ^ (C * Real.sqrt d) ≤ X.card → ∃ S ⊆ X, S.card = n ∧ IsRainbow S

/-- **Erdős's question** (`log₂ f_d(n) = o(d)`): for every `n` and every `ε > 0`, in all large
dimensions `d`, every set of at least `2^{ε d}` points of `ℝ^d` contains a rainbow `n`-point
subset. -/
def ErdosQuestionStatement : Prop :=
  ∀ n : ℕ, ∀ ε : ℝ, 0 < ε → ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ X : Finset (EuclideanSpace ℝ (Fin d)),
    (2 : ℝ) ^ (ε * d) ≤ X.card → ∃ S ⊆ X, S.card = n ∧ IsRainbow S

/-- **Lower bound** (`f_d(n) ≥ C(d+1, s) + 2` with `s = C(n,2) - 1`, for `d ≥ s`): for `n ≥ 3`
there is a set of `C(d+1, s) + 1` points of `ℝ^d` without a rainbow `n`-point subset. -/
def LowerBoundStatement : Prop :=
  ∀ n d : ℕ, 3 ≤ n → n.choose 2 - 1 ≤ d → ∃ X : Finset (EuclideanSpace ℝ (Fin d)),
    X.card = (d + 1).choose (n.choose 2 - 1) + 1 ∧ ∀ S ⊆ X, S.card = n → ¬ IsRainbow S

end Erdos1088
