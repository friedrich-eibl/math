import Erdos452.R2
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
open Real Finset Polynomial
namespace Erdos452

lemma eval_one_Dpoly (t : ℕ) (x : ℝ) (w : ℕ → ℤ) :
    (Dpoly t x w).eval 1 = ∑ n ∈ Nset x (hh t), ∑ T ∈ Tset t, ∏ p ∈ Tunion t T, f (hh t) w p n := by
  simp [Dpoly, Polynomial.eval_finsetSum, Polynomial.eval_prod]

lemma coeff_zero_Dpoly (t : ℕ) (ht : 1 ≤ t) (x : ℝ) (w : ℕ → ℤ) :
    (Dpoly t x w).coeff 0 = ((Nset x (hh t)).card * (Tset t).card : ℤ) * bw (hh t) w ^ (M t) := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  simp only [Dpoly, Polynomial.eval_finsetSum, Polynomial.eval_prod, eval_add, eval_C, eval_mul,
    eval_X, mul_zero, add_zero, Finset.prod_const]
  rw [Finset.sum_congr rfl (fun n _ => Finset.sum_congr rfl (fun T hT => by rw [card_Tunion ht hT]))]
  simp [Finset.sum_const]
  ring

lemma natDegree_Dpoly (t : ℕ) (ht : 1 ≤ t) (x : ℝ) (w : ℕ → ℤ) : (Dpoly t x w).natDegree ≤ M t := by
  unfold Dpoly
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro n _
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro T hT
  refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
  have : ∀ p ∈ Tunion t T, (C (bw (hh t) w) + C (f (hh t) w p n - bw (hh t) w) * X).natDegree ≤ 1 := by
    intro p _
    rw [add_comm]; exact Polynomial.natDegree_linear_le
  refine le_trans (Finset.sum_le_sum this) ?_
  simp [card_Tunion ht hT]

lemma eval_sub_coeff (t : ℕ) (ht : 1 ≤ t) (x : ℝ) (w : ℕ → ℤ) :
    |(Dpoly t x w).eval 1 - (Dpoly t x w).coeff 0| ≤ ∑ u ∈ Icc 1 (M t), |(Dpoly t x w).coeff u| := by
  rw [Polynomial.eval_eq_sum_range' (n := M t + 1) (by have := natDegree_Dpoly t ht x w; omega)]
  rw [Finset.sum_range_succ']
  simp only [one_pow, mul_one, add_sub_cancel_right]
  have e : ∑ u ∈ Icc 1 (M t), |(Dpoly t x w).coeff u| = ∑ k ∈ range (M t), |(Dpoly t x w).coeff (k + 1)| := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    simp [add_comm]
  rw [e]
  exact Finset.abs_sum_le_sum_abs _ _

end Erdos452
