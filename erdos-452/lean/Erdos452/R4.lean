import Erdos452.R3
import Erdos452.T3
open Real Finset Polynomial
namespace Erdos452

lemma hh_pos (t : ℕ) (ht : 20 ≤ t) : 1 ≤ hh t := by
  have hpow := pow_ge_sq t ht
  have hb1 : 0 < 16 * (t + 1) := by positivity
  have hb2 : 0 < 8 * (t + 1) := by positivity
  have hm := Nat.lt_mul_div_succ (2 ^ t) hb1
  have hJ : 1 ≤ J t := by unfold J; omega
  have hm2 : 2 ^ t ≤ 32 * (t + 1) * m t := by unfold m at *; nlinarith
  have hM : 8 * (t + 1) ≤ M t := by
    unfold M
    have : 8 * (t+1) ≤ m t := by
      have : 256 * (t+1)^2 ≤ 32 * (t + 1) * m t := le_trans hpow hm2
      nlinarith
    nlinarith
  unfold hh; exact (Nat.le_div_iff_mul_le hb2).2 (by linarith)

lemma M_ge (t : ℕ) : hh t * (8 * (t + 1)) ≤ M t := Nat.div_mul_le_self _ _

/-- Two-sided bound on `eval 1` from the averaging estimate. -/
lemma eval_bounds (t : ℕ) (ht : 1 ≤ t) (x : ℝ) (w : ℕ → ℤ)
    (hav : 2 * (M t : ℤ) * ∑ u ∈ Icc 1 (M t), |(Dpoly t x w).coeff u|
      ≤ ((Nset x (hh t)).card * (Tset t).card : ℤ) * bw (hh t) w ^ (M t)) :
    (2 * (M t : ℤ) - 1) * (((Nset x (hh t)).card * (Tset t).card : ℤ) * bw (hh t) w ^ (M t))
      ≤ 2 * (M t : ℤ) * (Dpoly t x w).eval 1 ∧
    2 * (M t : ℤ) * (Dpoly t x w).eval 1
      ≤ (2 * (M t : ℤ) + 1) * (((Nset x (hh t)).card * (Tset t).card : ℤ) * bw (hh t) w ^ (M t)) := by
  have h1 := eval_sub_coeff t ht x w
  rw [coeff_zero_Dpoly t ht x w] at h1
  have hM : (0:ℤ) ≤ 2 * M t := by positivity
  have h2 := mul_le_mul_of_nonneg_left h1 hM
  set E := (Dpoly t x w).eval 1
  set D := ((Nset x (hh t)).card * (Tset t).card : ℤ) * bw (hh t) w ^ (M t)
  have h4 : |2 * (M t : ℤ) * (E - D)| ≤ D := by
    rw [abs_mul, abs_of_nonneg hM]; exact le_trans h2 hav
  have h3 := abs_le.1 h4
  constructor <;> nlinarith [h3.1, h3.2]

lemma exp_contra (t h M : ℕ) (ht : 1 ≤ t) (hh1 : 1 ≤ h) (hht : h < 2 ^ t)
    (hM : h * (8 * (t + 1)) ≤ M)
    (H : ((4 * h : ℕ) : ℝ) ^ M ≤ 3 * 4 ^ t * h * ((4 * h - 3 : ℕ) : ℝ) ^ M) : False := by
  have hhr : (1:ℝ) ≤ h := by exact_mod_cast hh1
  have hpos : (0:ℝ) < 4 * h := by positivity
  have e1 : ((4 * h - 3 : ℕ) : ℝ) = 4 * h * (1 - 3 / (4 * h)) := by
    rw [Nat.cast_sub (by omega)]; push_cast; field_simp
  rw [e1, mul_pow] at H
  push_cast at H
  have hq : (0:ℝ) ≤ 1 - 3 / (4 * h) := by
    rw [sub_nonneg, div_le_one hpos]; linarith
  have hexp : (1 - 3 / (4 * (h:ℝ))) ^ M ≤ Real.exp (-(6 * ((t:ℝ) + 1))) := by
    calc (1 - 3 / (4 * (h:ℝ))) ^ M ≤ (Real.exp (-(3 / (4 * h)))) ^ M := by
          apply pow_le_pow_left₀ hq
          have := Real.add_one_le_exp (-(3 / (4 * (h:ℝ)))); linarith
      _ = Real.exp (-(3 / (4 * h)) * M) := by rw [← Real.exp_natCast_mul]; ring_nf
      _ ≤ Real.exp (-(6 * ((t:ℝ) + 1))) := by
          apply Real.exp_le_exp.2
          have hMr : (h:ℝ) * (8 * (t + 1)) ≤ M := by exact_mod_cast hM
          rw [neg_mul, neg_le_neg_iff, div_mul_eq_mul_div, le_div_iff₀ hpos]
          nlinarith
  have hpowpos : (0:ℝ) < (4 * (h:ℝ)) ^ M := by positivity
  have H2 : 1 ≤ 3 * 4 ^ t * h * Real.exp (-(6 * ((t:ℝ) + 1))) := by
    have : (4 * (h:ℝ)) ^ M ≤ 3 * 4 ^ t * h * ((4 * h) ^ M * Real.exp (-(6 * ((t:ℝ) + 1)))) := by
      calc (4 * (h:ℝ)) ^ M ≤ 3 * 4 ^ t * h * ((4 * h) ^ M * (1 - 3 / (4 * h)) ^ M) := H
        _ ≤ 3 * 4 ^ t * h * ((4 * h) ^ M * Real.exp (-(6 * ((t:ℝ) + 1)))) := by gcongr
    have : (4 * (h:ℝ)) ^ M * 1 ≤ (4 * (h:ℝ)) ^ M * (3 * 4 ^ t * h * Real.exp (-(6 * ((t:ℝ) + 1)))) := by
      nlinarith
    exact le_of_mul_le_mul_left this hpowpos
  have hhr2 : (h:ℝ) < 2 ^ t := by exact_mod_cast hht
  have h8 : (8:ℝ) ^ t ≤ Real.exp (6 * t) := by
    rw [show (6:ℝ) * t = t * 6 by ring, Real.exp_natCast_mul]
    · apply pow_le_pow_left₀ (by norm_num)
      have := Real.add_one_le_exp (2:ℝ)
      have h2 : Real.exp 6 = Real.exp 2 ^ 3 := by rw [← Real.exp_natCast_mul]; norm_num
      rw [h2]
      have h3 : (3:ℝ)^3 ≤ Real.exp 2 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      norm_num at h3; linarith
  have he6 : 3 < Real.exp 6 := by have := Real.add_one_le_exp (6:ℝ); linarith
  have hsplit : Real.exp (-(6 * ((t:ℝ) + 1))) = (Real.exp (6 * t))⁻¹ * (Real.exp 6)⁻¹ := by
    rw [← Real.exp_neg, ← Real.exp_neg, ← Real.exp_add]; ring_nf
  rw [hsplit] at H2
  have hE : 0 < Real.exp (6 * (t:ℝ)) := Real.exp_pos _
  have hE6 : 0 < Real.exp 6 := Real.exp_pos _
  have h48 : (4:ℝ) ^ t * 2 ^ t = 8 ^ t := by rw [← mul_pow]; norm_num
  have : 3 * 4 ^ t * (h:ℝ) * ((Real.exp (6 * t))⁻¹ * (Real.exp 6)⁻¹) < 1 := by
    rw [show 3 * 4 ^ t * (h:ℝ) * ((Real.exp (6 * t))⁻¹ * (Real.exp 6)⁻¹)
        = (3 * (4 ^ t * h)) / (Real.exp (6 * t) * Real.exp 6) by field_simp]
    rw [div_lt_one (by positivity)]
    have : (4:ℝ) ^ t * h < 8 ^ t := by
      rw [← h48]; exact mul_lt_mul_of_pos_left hhr2 (by positivity)
    nlinarith
  linarith

end Erdos452
