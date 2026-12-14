import Erdos452.Skeleton
import Mathlib.Analysis.Complex.ExponentialBounds
open Real Finset
namespace Erdos452

lemma pow_ge_sq (t : ℕ) (ht : 20 ≤ t) : 256 * (t + 1) ^ 2 ≤ 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h2 : (2:ℕ) ^ (k + 1) = 2 * 2 ^ k := by ring
    rw [h2]
    nlinarith

/-- Natural-number core of the size estimate: `J 2^t ≤ 512 (t+1)^2 h`. -/
lemma h_nat (t : ℕ) (ht : 20 ≤ t) : J t * 2 ^ t ≤ 512 * (t + 1) ^ 2 * hh t := by
  have hpow := pow_ge_sq t ht
  have hb1 : 0 < 16 * (t + 1) := by positivity
  have hb2 : 0 < 8 * (t + 1) := by positivity
  have hm := Nat.lt_mul_div_succ (2 ^ t) hb1   -- 2^t < 16(t+1) (m+1)
  have hJ : 1 ≤ J t := by unfold J; omega
  -- m ≥ 1 and 32(t+1) m ≥ 2^t
  have hm1 : 1 ≤ m t := by
    unfold m; apply (Nat.le_div_iff_mul_le hb1).2; nlinarith
  have hm2 : 2 ^ t ≤ 32 * (t + 1) * m t := by unfold m at *; nlinarith
  -- M ≥ 8(t+1)
  have hM : 8 * (t + 1) ≤ M t := by
    unfold M
    have : 8 * (t+1) ≤ m t := by
      have : 256 * (t+1)^2 ≤ 32 * (t + 1) * m t := le_trans hpow hm2
      nlinarith
    nlinarith
  have hh' := Nat.lt_mul_div_succ (M t) hb2   -- M < 8(t+1)(h+1)
  have hh1 : 1 ≤ hh t := by
    unfold hh; exact (Nat.le_div_iff_mul_le hb2).2 (by linarith)
  have hh2 : M t ≤ 16 * (t + 1) * hh t := by unfold hh at *; nlinarith
  have : J t * 2 ^ t ≤ J t * (32 * (t + 1) * m t) := Nat.mul_le_mul_left _ hm2
  calc J t * 2 ^ t ≤ J t * (32 * (t + 1) * m t) := this
    _ = 32 * (t + 1) * M t := by unfold M; ring
    _ ≤ 32 * (t + 1) * (16 * (t + 1) * hh t) := Nat.mul_le_mul_left _ hh2
    _ = 512 * (t + 1) ^ 2 * hh t := by ring

theorem h_large' : ∃ t₀ : ℕ, ∀ t ≥ t₀, ∀ x : ℝ, OnScale t x →
    Real.log x * Real.log (Real.log (Real.log x)) ≤ 32768 * hh t * (Real.log (Real.log x)) ^ 2 := by
  refine ⟨20, fun t ht x hx => ?_⟩
  obtain ⟨hx1, hx2⟩ := hx
  have hl2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hl2' : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hxpos : 0 < x := lt_of_lt_of_le (by positivity) hx1
  -- log x bounds
  have hlx_up : Real.log x ≤ 2 ^ (t+1) := by
    have h := Real.log_lt_log hxpos hx2
    rw [Real.log_pow] at h; push_cast at h
    have : (0:ℝ) ≤ 2 ^ (t+1) := by positivity
    nlinarith
  have hlx_lo : (2:ℝ) ^ t * Real.log 2 ≤ Real.log x := by
    have h := Real.log_le_log (by positivity) hx1
    rw [Real.log_pow] at h; push_cast at h; linarith
  have hlxpos : 0 < Real.log x := lt_of_lt_of_le (by positivity) hlx_lo
  -- log log x bounds
  set L := Real.log (Real.log x) with hL
  have hL_up : L ≤ t + 1 := by
    have h := Real.log_le_log hlxpos hlx_up
    rw [Real.log_pow] at h; push_cast at h
    have : (0:ℝ) ≤ t + 1 := by positivity
    nlinarith
  have hL_lo : ((t:ℝ) + 1) / 4 ≤ L := by
    have h := Real.log_le_log (by positivity) hlx_lo
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h
    have hll : 1 - (Real.log 2)⁻¹ ≤ Real.log (Real.log 2) := Real.one_sub_inv_le_log_of_pos (by linarith)
    have hinv : (Real.log 2)⁻¹ < 1.45 := by
      rw [inv_lt_comm₀ (by linarith) (by norm_num)]; norm_num; linarith
    have ht' : (20:ℝ) ≤ t := by exact_mod_cast ht
    push_cast at h
    nlinarith
  have hLpos : 0 < L := lt_of_lt_of_le (by positivity) hL_lo
  -- log log log x ≤ 2 J
  have hL3_up : Real.log L ≤ 2 * (J t : ℝ) := by
    have h1 : Real.log L ≤ Real.log ((t:ℝ) + 1) := Real.log_le_log hLpos hL_up
    have hs := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (t + 1)
    have hs' : ((t:ℝ) + 1) < 2 ^ (s t + 1) := by unfold s; exact_mod_cast hs
    have h2 : Real.log ((t:ℝ) + 1) < (s t + 1 : ℕ) * Real.log 2 := by
      rw [← Real.log_pow]; exact Real.log_lt_log (by positivity) (by exact_mod_cast hs')
    have hJ : s t + 1 ≤ 2 * J t := by unfold J; omega
    have hJ' : ((s t + 1 : ℕ) : ℝ) ≤ 2 * (J t : ℝ) := by exact_mod_cast hJ
    have : (0:ℝ) ≤ ((s t + 1 : ℕ) : ℝ) := by positivity
    nlinarith
  have hL3_nonneg : 0 ≤ Real.log L := Real.log_nonneg (by
    have : (21:ℝ) ≤ t + 1 := by have : (20:ℝ) ≤ t := by exact_mod_cast ht
                                linarith
    linarith)
  -- natural-number estimate
  have hnat := h_nat t ht
  have hnat' : (J t : ℝ) * 2 ^ t ≤ 512 * ((t:ℝ) + 1) ^ 2 * hh t := by exact_mod_cast hnat
  have hsq : ((t:ℝ) + 1) ^ 2 ≤ 16 * L ^ 2 := by nlinarith
  have hh0 : (0:ℝ) ≤ hh t := by positivity
  calc Real.log x * Real.log L ≤ 2 ^ (t+1) * (2 * (J t : ℝ)) :=
        mul_le_mul hlx_up hL3_up hL3_nonneg (by positivity)
    _ = 4 * ((J t : ℝ) * 2 ^ t) := by ring
    _ ≤ 4 * (512 * ((t:ℝ) + 1) ^ 2 * hh t) := by linarith
    _ ≤ 4 * (512 * (16 * L ^ 2) * hh t) := by nlinarith
    _ = 32768 * hh t * L ^ 2 := by ring

end Erdos452
