import Mathlib

/-!
# Erdős problem #938: the statements

Read this file to confirm that the statements say what you want; everything else is proof.

Let `n₁ < n₂ < ⋯` be the powerful numbers. Erdős asked whether only finitely many
three consecutive terms `n_k, n_{k+1}, n_{k+2}` form an arithmetic progression.
We write such a progression as `x, x + d, x + 2d` with `d > 0`.

`A X` counts these progressions with last term at most `X`. `R X` counts those that are
*reduced*: there is no `k > 1` such that `k²` divides all three terms and all three
quotients are still powerful. (Writing each term uniquely as `a²b³` with `b` squarefree,
this says `gcd(a₀, a₁, a₂) = 1`.)
-/

namespace Erdos938

open Classical

/-- `n` is powerful: positive, and every prime factor divides it at least twice. -/
def Powerful (n : ℕ) : Prop :=
  0 < n ∧ ∀ p ∈ n.primeFactors, p ^ 2 ∣ n

/-- `x, x + d, x + 2d` are three consecutive powerful numbers in arithmetic progression. -/
def ConsecAP (x d : ℕ) : Prop :=
  0 < d ∧ Powerful x ∧ Powerful (x + d) ∧ Powerful (x + 2 * d) ∧
    ∀ n, x < n → n < x + 2 * d → n ≠ x + d → ¬ Powerful n

/-- No square `k² > 1` can be divided out of all three terms leaving powerful numbers. -/
def Reduced (x d : ℕ) : Prop :=
  ∀ k : ℕ, k ^ 2 ∣ x → k ^ 2 ∣ x + d → k ^ 2 ∣ x + 2 * d →
    Powerful (x / k ^ 2) → Powerful ((x + d) / k ^ 2) → Powerful ((x + 2 * d) / k ^ 2) → k = 1

/-- `A X`: the number of such progressions with last term `x + 2d ≤ X`. -/
noncomputable def A (X : ℕ) : ℕ :=
  ((Finset.range (X + 1) ×ˢ Finset.range (X + 1)).filter
    (fun p => ConsecAP p.1 p.2 ∧ p.1 + 2 * p.2 ≤ X)).card

/-- `R X`: the number of reduced such progressions with last term `x + 2d ≤ X`. -/
noncomputable def R (X : ℕ) : ℕ :=
  ((Finset.range (X + 1) ×ˢ Finset.range (X + 1)).filter
    (fun p => ConsecAP p.1 p.2 ∧ Reduced p.1 p.2 ∧ p.1 + 2 * p.2 ≤ X)).card

/-- **Theorem 1 (a)**: `R(X) ≪ X^{2/5}`. -/
def RBoundStatement : Prop :=
  ∃ C : ℝ, ∀ X : ℕ, (R X : ℝ) ≤ C * (X : ℝ) ^ (2 / 5 : ℝ)

/-- **Theorem 1 (b)**: `A(X) ≪ X^{9/20}`, from (a) and the reduction. -/
def ABoundStatement : Prop :=
  ∃ C : ℝ, ∀ X : ℕ, (A X : ℝ) ≤ C * (X : ℝ) ^ (9 / 20 : ℝ)

/-- **Theorem 1 (c)**: `A` is unbounded if and only if `R` is unbounded. -/
def UnboundedIffStatement : Prop :=
  (∀ N : ℕ, ∃ X, N ≤ A X) ↔ (∀ N : ℕ, ∃ X, N ≤ R X)

/-- The radical: the product of the distinct prime factors. -/
def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

/-- The classical `abc` conjecture, used only as a hypothesis: for every `ρ > 0` there is
`K` with `c^{1-ρ} ≤ K · rad(abc)` for all coprime positive `a + b = c`. -/
def ABC : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    (c : ℝ) ^ (1 - ρ) ≤ K * (rad (a * b * c) : ℝ)

/-- **Proposition (abc)**: assuming `abc`, `A(X) ≪_ε X^ε` for every `ε > 0`. -/
def ABCBoundStatement : Prop :=
  ABC → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ X : ℕ, (A X : ℝ) ≤ C * (X : ℝ) ^ ε

end Erdos938
