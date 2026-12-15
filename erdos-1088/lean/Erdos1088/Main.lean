import Erdos1088.Statement
import Erdos1088.Bounds

/-!
# Erdős problem #1088: the main theorems
-/

open Finset Module

namespace Erdos1088

lemma isRainbow_of_rb {V : Type*} [NormedAddCommGroup V] [DecidableEq V] {S : Finset V}
    (h : Rb sqd S) : IsRainbow S := by
  intro x hx y hy u hu v hv hxy huv hd
  have : sqd x y = sqd u v := by simp only [sqd, ← dist_eq_norm, hd]
  rw [Sym2.eq_iff]
  exact h x hx y hy u hu v hv hxy huv this

/-- **Theorem 1**: `f_d(n) ≤ 2^{C_n √d}`. -/
theorem upperBound_main : UpperBoundStatement := by
  classical
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, fun d _ X _ => ⟨∅, Finset.empty_subset _, rfl, ?_⟩⟩
    intro x hx; simp at hx
  refine ⟨8 * c6 n + 1, fun d hd X hX => ?_⟩
  by_contra hcon
  push_neg at hcon
  have hfree : ∀ U ⊆ X, U.card = n → ¬ Rb sqd U := fun U hU hUc hrb =>
    hcon U hU hUc (isRainbow_of_rb hrb)
  have hbound := good_all n hn d (EuclideanSpace ℝ (Fin d)) (by simp) X hfree
  have h1 : (X.card : ℝ) ≤ (2 : ℝ) ^ ((8 * c6 n : ℝ) * Real.sqrt d) :=
    (Nat.cast_le.2 hbound).trans (Nat.floor_le (by positivity))
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.2 (by exact_mod_cast hd)
  have h2 : (2 : ℝ) ^ ((8 * c6 n : ℝ) * Real.sqrt d) < (2 : ℝ) ^ ((8 * c6 n + 1 : ℝ) * Real.sqrt d) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by nlinarith)
  push_cast at hX
  linarith

/-- **Corollary**: an affirmative answer to Erdős's question, `log₂ f_d(n) = o(d)`. -/
theorem erdosQuestion_main : ErdosQuestionStatement := by
  intro n ε hε
  obtain ⟨C, hC⟩ := upperBound_main n
  set C' := max C 0
  refine ⟨⌈(C' / ε) ^ 2⌉₊ + 1, fun d hd X hX => hC d (by omega) X ?_⟩
  refine le_trans ?_ hX
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hd0 : (0 : ℝ) ≤ d := by positivity
  have hsq : C' / ε ≤ Real.sqrt d := by
    rw [Real.le_sqrt (by positivity) hd0]
    have := Nat.le_ceil ((C' / ε) ^ 2)
    have : ((⌈(C' / ε) ^ 2⌉₊ : ℕ) : ℝ) ≤ d := by exact_mod_cast (by omega : ⌈(C' / ε) ^ 2⌉₊ ≤ d)
    linarith
  have h1 : C' ≤ ε * Real.sqrt d := by
    rw [div_le_iff₀ hε] at hsq; linarith
  have h2 : C * Real.sqrt d ≤ C' * Real.sqrt d :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
  have h3 : C' * Real.sqrt d ≤ ε * Real.sqrt d * Real.sqrt d :=
    mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
  have h4 : ε * Real.sqrt d * Real.sqrt d = ε * d := by
    rw [mul_assoc, Real.mul_self_sqrt hd0]
  linarith

end Erdos1088
