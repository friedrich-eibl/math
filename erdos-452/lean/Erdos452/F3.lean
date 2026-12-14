import Erdos452.F2
import Mathlib.NumberTheory.Harmonic.Bounds
/-! # The ℓ¹ bound for the Fourier coefficients (eq. (local)) -/
open Real Finset Complex
namespace Erdos452

lemma dZ_ge (a p : ℕ) (ha : 1 ≤ a) (hap : a < p) :
    ((min a (p - a) : ℕ) : ℝ) / p ≤ dZ (a / p) := by
  have hp : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  unfold dZ
  set k := round ((a:ℝ) / p)
  rcases le_or_gt k 0 with hk | hk
  · have hk' : (k:ℝ) ≤ 0 := by exact_mod_cast hk
    have h1 : (a:ℝ) / p ≤ |(a:ℝ) / p - k| := by
      rw [abs_of_nonneg (by have : 0 ≤ (a:ℝ)/p := by positivity
                            linarith)]; linarith
    calc ((min a (p - a) : ℕ) : ℝ) / p ≤ (a:ℝ) / p := by
          apply div_le_div_of_nonneg_right _ hp.le; exact Nat.cast_le.2 (min_le_left _ _)
      _ ≤ _ := h1
  · have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
    have hpa : ((p - a : ℕ) : ℝ) = p - a := by push_cast [Nat.cast_sub hap.le]; ring
    have hle : (a:ℝ) / p ≤ 1 := by rw [div_le_one hp]; exact_mod_cast hap.le
    have h1 : ((p - a : ℕ) : ℝ) / p ≤ |(a:ℝ) / p - k| := by
      rw [hpa, abs_sub_comm, abs_of_nonneg (by linarith), sub_div, div_self hp.ne']; linarith
    calc ((min a (p - a) : ℕ) : ℝ) / p ≤ ((p - a : ℕ) : ℝ) / p := by
          apply div_le_div_of_nonneg_right _ hp.le; exact Nat.cast_le.2 (min_le_right _ _)
      _ ≤ _ := h1

lemma norm_sum_e_Icc (a p h : ℕ) (ha : 1 ≤ a) (hap : a < p) :
    ‖∑ i ∈ Icc 1 h, e (a * i / p)‖ ≤ (p : ℝ) / (2 * a) + (p : ℝ) / (2 * (p - a : ℕ)) := by
  have hp : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have e1 : ∑ i ∈ Icc 1 h, e (a * i / p) = ∑ n ∈ Ico 1 (1 + h), e (n * ((a:ℝ) / p)) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, add_comm h 1]
    apply Finset.sum_congr rfl; intro i _; congr 1; ring
  rw [e1, geom_bound_shift]
  have hd := dZ_ge a p ha hap
  have hmin : (0:ℝ) < (min a (p - a) : ℕ) := by
    exact_mod_cast (show 0 < min a (p - a) by omega)
  have hdpos : 0 < dZ (a / p) := lt_of_lt_of_le (div_pos hmin hp) hd
  refine le_trans (geom_bound _ _ hdpos) ?_
  have hm : (min a (p - a) : ℕ) ≤ (min a (p - a) : ℕ) := le_rfl
  rw [div_le_iff₀ (by positivity)]
  have ha' : (0:ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hpa' : (0:ℝ) < (p - a : ℕ) := by exact_mod_cast (show 0 < p - a by omega)
  rcases le_total a (p - a) with hle | hle
  · rw [min_eq_left hle] at hd
    have : (a:ℝ) / p * (p / (2 * a)) = 1 / 2 := by field_simp
    have h2 : 0 ≤ (p:ℝ) / (2 * (p - a : ℕ)) := by positivity
    have h3 := mul_le_mul_of_nonneg_left hd (show (0:ℝ) ≤ p / (2 * a) by positivity)
    have h4 : 0 ≤ (p:ℝ) / (2 * (p - a : ℕ)) * dZ (a / p) := mul_nonneg h2 hdpos.le
    nlinarith
  · rw [min_eq_right hle] at hd
    have : ((p - a : ℕ) : ℝ) / p * (p / (2 * (p - a : ℕ))) = 1 / 2 := by field_simp
    have h2 : 0 ≤ (p:ℝ) / (2 * a) := by positivity
    have h3 := mul_le_mul_of_nonneg_left hd (show (0:ℝ) ≤ p / (2 * (p - a : ℕ)) by positivity)
    have h4 : 0 ≤ (p:ℝ) / (2 * a) * dZ (a / p) := mul_nonneg h2 hdpos.le
    nlinarith

lemma sum_inv_Ico (p : ℕ) (hp : 1 ≤ p) :
    ∑ a ∈ Ico 1 p, (1:ℝ) / a ≤ 1 + Real.log p := by
  have h1 : ∑ a ∈ Ico 1 p, (1:ℝ) / a = (harmonic (p - 1) : ℝ) := by
    rw [harmonic, Finset.sum_Ico_eq_sum_range]
    push_cast
    apply Finset.sum_congr rfl; intro i _; rw [add_comm]; simp
  rw [h1]
  refine le_trans (harmonic_le_one_add_log (p - 1)) ?_
  rcases Nat.eq_or_lt_of_le hp with h | h
  · subst h; simp
  · have : ((p - 1 : ℕ) : ℝ) ≤ p := by push_cast [Nat.cast_sub hp]; linarith
    have h0 : (0:ℝ) < (p - 1 : ℕ) := by exact_mod_cast (show 0 < p - 1 by omega)
    linarith [Real.log_le_log h0 this]

lemma sum_inv_Ico_reflect (p : ℕ) :
    ∑ a ∈ Ico 1 p, (1:ℝ) / ((p - a : ℕ) : ℝ) = ∑ a ∈ Ico 1 p, (1:ℝ) / a := by
  apply Finset.sum_bij' (fun a _ => p - a) (fun a _ => p - a)
  · intro a ha; simp at ha ⊢; omega
  · intro a ha; simp at ha ⊢; omega
  · intro a ha; simp at ha; omega
  · intro a ha; simp at ha; omega
  · intro a ha; simp at ha
    congr 2

/-- ℓ¹ bound for the geometric sums: `∑_{1≤a<p} ‖∑_{i=1}^h e(ai/p)‖ ≤ p (1 + log p)`. -/
lemma sum_norm_geom (p h : ℕ) (hp : 2 ≤ p) :
    ∑ a ∈ Ico 1 p, ‖∑ i ∈ Icc 1 h, e (a * i / p)‖ ≤ p * (1 + Real.log p) := by
  calc ∑ a ∈ Ico 1 p, ‖∑ i ∈ Icc 1 h, e (a * i / p)‖
      ≤ ∑ a ∈ Ico 1 p, ((p : ℝ) / (2 * a) + (p : ℝ) / (2 * (p - a : ℕ))) := by
        apply Finset.sum_le_sum; intro a ha; simp at ha
        exact norm_sum_e_Icc a p h ha.1 ha.2
    _ = (p : ℝ) / 2 * (∑ a ∈ Ico 1 p, (1:ℝ) / a + ∑ a ∈ Ico 1 p, (1:ℝ) / ((p - a : ℕ) : ℝ)) := by
        rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro a _; field_simp
    _ = (p : ℝ) * ∑ a ∈ Ico 1 p, (1:ℝ) / a := by rw [sum_inv_Ico_reflect]; ring
    _ ≤ p * (1 + Real.log p) := by
        apply mul_le_mul_of_nonneg_left (sum_inv_Ico p (by omega)) (by positivity)

/-- For the weights used (unmarked, or marked at `i₀ ∈ [1,h]`):
`‖cw(a)‖ ≤ 4 ‖∑_i e(ai/p)‖ + 3`. -/
lemma norm_cw_le_geom (h : ℕ) (w : ℕ → ℤ) (hw : w = unmarked ∨ ∃ i₀ ∈ Icc 1 h, w = marked i₀)
    (p a : ℕ) : ‖cw h w p a‖ ≤ 4 * ‖∑ i ∈ Icc 1 h, e (a * i / p)‖ + 3 := by
  rcases hw with rfl | ⟨i₀, hi₀, rfl⟩
  · unfold cw unmarked; simp only [Int.cast_one, one_mul]
    have := norm_nonneg (∑ i ∈ Icc 1 h, e (a * i / p)); linarith
  · unfold cw marked
    have : ∑ i ∈ Icc 1 h, ((if i = i₀ then (1:ℤ) else 4 : ℤ) : ℂ) * e (a * i / p)
        = 4 * ∑ i ∈ Icc 1 h, e (a * i / p) - 3 * e (a * i₀ / p) := by
      rw [Finset.mul_sum]
      rw [← Finset.add_sum_erase _ _ hi₀, ← Finset.add_sum_erase _ _ hi₀]
      have hrest : ∑ i ∈ (Icc 1 h).erase i₀, ((if i = i₀ then (1:ℤ) else 4 : ℤ) : ℂ) * e (a * i / p)
          = ∑ i ∈ (Icc 1 h).erase i₀, 4 * e (a * i / p) := by
        apply Finset.sum_congr rfl; intro i hi
        rw [if_neg (Finset.ne_of_mem_erase hi)]; push_cast; ring
      rw [hrest]; simp; ring
    rw [this]
    calc ‖4 * ∑ i ∈ Icc 1 h, e (a * i / p) - 3 * e (a * i₀ / p)‖
        ≤ ‖4 * ∑ i ∈ Icc 1 h, e (a * i / p)‖ + ‖3 * e (a * i₀ / p)‖ := norm_sub_le _ _
      _ = 4 * ‖∑ i ∈ Icc 1 h, e (a * i / p)‖ + 3 := by
        rw [norm_mul, norm_mul, norm_e]; norm_num

/-- eq. (local): `∑_{1≤a<p} ‖cw(a)‖ ≤ 4p(1 + log p) + 3p`. -/
lemma sum_norm_cw (h : ℕ) (w : ℕ → ℤ) (hw : w = unmarked ∨ ∃ i₀ ∈ Icc 1 h, w = marked i₀)
    (p : ℕ) (hp : 2 ≤ p) :
    ∑ a ∈ Ico 1 p, ‖cw h w p a‖ ≤ 4 * p * (1 + Real.log p) + 3 * p := by
  calc ∑ a ∈ Ico 1 p, ‖cw h w p a‖ ≤ ∑ a ∈ Ico 1 p, (4 * ‖∑ i ∈ Icc 1 h, e (a * i / p)‖ + 3) :=
        Finset.sum_le_sum (fun a _ => norm_cw_le_geom h w hw p a)
    _ = 4 * ∑ a ∈ Ico 1 p, ‖∑ i ∈ Icc 1 h, e (a * i / p)‖ + 3 * (p - 1 : ℕ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp; ring
    _ ≤ 4 * (p * (1 + Real.log p)) + 3 * p := by
        have := sum_norm_geom p h hp
        have h2 : ((p - 1 : ℕ) : ℝ) ≤ p := by push_cast [Nat.cast_sub (by omega : 1 ≤ p)]; linarith
        linarith
    _ = 4 * p * (1 + Real.log p) + 3 * p := by ring

end Erdos452
