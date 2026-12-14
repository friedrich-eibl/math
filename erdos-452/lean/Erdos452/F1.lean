import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Algebra.Order.Round
/-! # Additive characters `e(u) = exp(2πiu)` and the geometric-sum bound -/
open Real Finset Complex
namespace Erdos452

noncomputable def e (u : ℝ) : ℂ := Complex.exp (Complex.I * ((2 * π * u : ℝ) : ℂ))

/-- Distance to the nearest integer. -/
noncomputable def dZ (u : ℝ) : ℝ := |u - round u|

lemma e_add (u v : ℝ) : e (u + v) = e u * e v := by
  unfold e; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma norm_e (u : ℝ) : ‖e u‖ = 1 := by
  unfold e; rw [Complex.norm_exp_I_mul_ofReal]

lemma e_int (k : ℤ) : e k = 1 := by
  unfold e
  rw [show Complex.I * ((2 * π * (k:ℝ) : ℝ) : ℂ) = (k : ℂ) * (2 * π * Complex.I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

lemma e_add_int (u : ℝ) (k : ℤ) : e (u + k) = e u := by rw [e_add, e_int, mul_one]

lemma e_nat_mul (n : ℕ) (u : ℝ) : e (n * u) = e u ^ n := by
  unfold e; rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring

lemma norm_e_sub_one (u : ℝ) : ‖e u - 1‖ = 2 * |Real.sin (π * u)| := by
  unfold e
  rw [Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [show 2 * π * u / 2 = π * u by ring, Real.norm_eq_abs, abs_mul]; norm_num

lemma dZ_le_half (u : ℝ) : dZ u ≤ 1 / 2 := abs_sub_round u

lemma sin_ge_dZ (u : ℝ) : 2 * dZ u ≤ |Real.sin (π * u)| := by
  have hsin : |Real.sin (π * u)| = |Real.sin (π * (u - round u))| := by
    rw [show π * (u - round u) = π * u - ((round u : ℤ) : ℝ) * π by ring,
      Real.sin_sub_int_mul_pi, abs_mul]
    simp
  rw [hsin]
  set y := u - round u
  have hy : |y| ≤ 1 / 2 := abs_sub_round u
  unfold dZ
  rcases le_total 0 y with h | h
  · rw [abs_of_nonneg h] at hy ⊢
    have := Real.mul_le_sin (x := π * y) (by positivity) (by nlinarith [Real.pi_pos])
    have h0 : (0:ℝ) ≤ 2 / π * (π * y) := by positivity
    rw [abs_of_nonneg (le_trans h0 this)]
    have hpi : 2 / π * (π * y) = 2 * y := by field_simp
    linarith
  · rw [abs_of_nonpos h] at hy ⊢
    have := Real.mul_le_sin (x := π * (-y)) (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    rw [show π * (-y) = -(π * y) by ring, Real.sin_neg] at this
    have h0 : (0:ℝ) ≤ 2 / π * -(π * y) := by
      have : 0 ≤ -(π * y) := by nlinarith [Real.pi_pos]
      positivity
    rw [abs_of_nonpos (by linarith)]
    have hpi : 2 / π * -(π * y) = 2 * (-y) := by field_simp
    linarith

/-- Geometric-sum bound: `‖∑_{k<L} e(k u)‖ ≤ 1 / (2 dZ u)` (trivially `≤ L`). -/
lemma geom_bound (u : ℝ) (L : ℕ) (hu : 0 < dZ u) :
    ‖∑ k ∈ range L, e (k * u)‖ ≤ 1 / (2 * dZ u) := by
  have hs := sin_ge_dZ u
  have hne : e u ≠ 1 := by
    intro h
    have := norm_e_sub_one u
    rw [h, sub_self, norm_zero] at this
    linarith
  simp_rw [e_nat_mul]
  rw [geom_sum_eq hne, norm_div]
  have h1 : ‖e u ^ L - 1‖ ≤ 2 := by
    calc ‖e u ^ L - 1‖ ≤ ‖e u ^ L‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, norm_e]; norm_num
  rw [norm_e_sub_one]
  have hpos : 0 < 2 * |Real.sin (π * u)| := by linarith
  rw [div_le_div_iff₀ hpos (by linarith)]
  nlinarith

lemma geom_bound_trivial (u : ℝ) (L : ℕ) : ‖∑ k ∈ range L, e (k * u)‖ ≤ L := by
  calc ‖∑ k ∈ range L, e (k * u)‖ ≤ ∑ k ∈ range L, ‖e (k * u)‖ := norm_sum_le _ _
    _ = L := by simp [norm_e]

/-- Shifted interval version. -/
lemma geom_bound_shift (u : ℝ) (n₀ L : ℕ) :
    ‖∑ n ∈ Ico n₀ (n₀ + L), e (n * u)‖ = ‖∑ k ∈ range L, e (k * u)‖ := by
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  have : ∀ k ∈ range L, e (((n₀ + k : ℕ) : ℝ) * u) = e (n₀ * u) * e (k * u) := by
    intro k _; rw [← e_add]; congr 1; push_cast; ring
  rw [Finset.sum_congr rfl this, ← Finset.mul_sum, norm_mul, norm_e, one_mul]

end Erdos452
