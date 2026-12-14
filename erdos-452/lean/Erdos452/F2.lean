import Erdos452.F1
import Erdos452.Skeleton
import Mathlib.Analysis.SpecialFunctions.Complex.Log
/-! # Character sums modulo `p` and the Fourier expansion of `f_p` -/
open Real Finset Complex
namespace Erdos452

lemma e_zero : e 0 = 1 := by simpa using e_int 0

lemma e_eq_one_iff (u : ℝ) : e u = 1 ↔ ∃ k : ℤ, u = k := by
  unfold e
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have : (u : ℂ) = n := by
      have h2 : Complex.I * (2 * π * u) = Complex.I * (2 * π * n) := by
        push_cast at hn; rw [hn]; ring
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      have := mul_left_cancel₀ hI h2
      have h2pi : (2 * π : ℂ) ≠ 0 := by simpa using hpi
      exact mul_left_cancel₀ h2pi this
    exact_mod_cast this
  · rintro ⟨k, rfl⟩
    exact ⟨k, by push_cast; ring⟩

/-- `∑_{a<p} e(a k / p) = p · [p ∣ k]`. -/
lemma char_sum (p k : ℕ) (hp : 0 < p) :
    ∑ a ∈ range p, e (a * k / p) = if p ∣ k then (p : ℂ) else 0 := by
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have hrw : ∀ a ∈ range p, e (a * k / p) = e (k / p) ^ a := by
    intro a _; rw [← e_nat_mul]; congr 1; ring
  rw [Finset.sum_congr rfl hrw]
  split_ifs with hdvd
  · have h1 : e (k / p) = 1 := by
      obtain ⟨c, hc⟩ := hdvd
      rw [e_eq_one_iff]; exact ⟨c, by rw [hc]; push_cast; field_simp⟩
    simp [h1]
  · have hne : e (k / p) ≠ 1 := by
      rw [Ne, e_eq_one_iff]
      rintro ⟨c, hc⟩
      apply hdvd
      have : (k : ℝ) = p * c := by field_simp at hc; linarith
      have hc0 : 0 ≤ c := by
        have : (0:ℝ) ≤ p * c := by rw [← this]; positivity
        have := nonneg_of_mul_nonneg_right this (by positivity)
        exact_mod_cast this
      refine ⟨c.toNat, ?_⟩
      have h2 : (k : ℤ) = p * c := by exact_mod_cast this
      have h3 := Int.toNat_of_nonneg hc0
      zify; rw [h3]; exact h2
    rw [geom_sum_eq hne]
    have : e (k / p) ^ p = 1 := by
      rw [← e_nat_mul, show (p : ℝ) * (k / p) = (k : ℤ) by push_cast; field_simp, e_int]
    rw [this]; simp

/-- Fourier coefficient `b · c_p(a) = ∑_i w_i e(a i / p)`. -/
noncomputable def cw (h : ℕ) (w : ℕ → ℤ) (p a : ℕ) : ℂ :=
  ∑ i ∈ Icc 1 h, (w i : ℂ) * e (a * i / p)

/-- Fourier expansion: `f_p(n) = ∑_{a<p} cw(a) e(a n / p)`. -/
lemma f_expand (h : ℕ) (w : ℕ → ℤ) (p n : ℕ) (hp : 0 < p) :
    (f h w p n : ℂ) = ∑ a ∈ range p, cw h w p a * e (a * n / p) := by
  unfold f cw
  push_cast
  have : ∀ i ∈ Icc 1 h, (p : ℂ) * (if p ∣ n + i then (w i : ℂ) else 0)
      = ∑ a ∈ range p, (w i : ℂ) * e (a * i / p) * e (a * n / p) := by
    intro i _
    have hc := char_sum p (n + i) hp
    have hsplit : ∀ a ∈ range p, (w i : ℂ) * e (a * i / p) * e (a * n / p)
        = (w i : ℂ) * e (a * ((n + i : ℕ) : ℝ) / p) := by
      intro a _; rw [mul_assoc, ← e_add]; congr 2; push_cast; ring
    rw [Finset.sum_congr rfl hsplit, ← Finset.mul_sum, hc]
    split_ifs <;> ring
  rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl this, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.sum_mul]

lemma cw_zero (h : ℕ) (w : ℕ → ℤ) (p : ℕ) : cw h w p 0 = (bw h w : ℂ) := by
  unfold cw bw; push_cast
  apply Finset.sum_congr rfl; intro i _
  simp [e_zero]

/-- `f_p(n) - b = ∑_{1 ≤ a < p} cw(a) e(a n / p)`. -/
lemma f_sub_expand (h : ℕ) (w : ℕ → ℤ) (p n : ℕ) (hp : 0 < p) :
    ((f h w p n - bw h w : ℤ) : ℂ) = ∑ a ∈ Ico 1 p, cw h w p a * e (a * n / p) := by
  push_cast
  rw [f_expand h w p n hp, Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) hp]
  simp [cw_zero, e_zero]

lemma norm_cw_le (h : ℕ) (w : ℕ → ℤ) (hw : ∀ i, 0 ≤ w i) (p a : ℕ) :
    ‖cw h w p a‖ ≤ bw h w := by
  unfold cw bw
  calc ‖∑ i ∈ Icc 1 h, (w i : ℂ) * e (a * i / p)‖ ≤ ∑ i ∈ Icc 1 h, ‖(w i : ℂ) * e (a * i / p)‖ :=
        norm_sum_le _ _
    _ = ∑ i ∈ Icc 1 h, (w i : ℝ) := by
        apply Finset.sum_congr rfl; intro i _
        rw [norm_mul, norm_e, mul_one]
        have := hw i
        rw [show (w i : ℂ) = ((w i : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by exact_mod_cast this)]
    _ = ((∑ i ∈ Icc 1 h, w i : ℤ) : ℝ) := by push_cast; rfl

end Erdos452
