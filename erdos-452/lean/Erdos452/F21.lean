import Erdos452.F20
import Erdos452.R2
import Erdos452.R4
/-! # Lemma 2 (averaging), fully proved -/
open Real Finset
namespace Erdos452

open Classical

lemma w_facts (h : ℕ) (hh1 : 1 ≤ h) (w : ℕ → ℤ) (hw : w = unmarked ∨ ∃ i₀ ∈ Icc 1 h, w = marked i₀) :
    (∀ i, 0 ≤ w i) ∧ (h : ℤ) ≤ bw h w := by
  rcases hw with rfl | ⟨i₀, hi₀, rfl⟩
  · exact ⟨fun _ => by simp [unmarked], by rw [bw_unmarked]⟩
  · refine ⟨fun i => by unfold marked; split_ifs <;> norm_num, ?_⟩
    rw [bw_marked h i₀ hi₀]
    have : (1:ℤ) ≤ h := by exact_mod_cast hh1
    linarith

/-- The local ℓ¹ mass of a prime in range `j` is at most `2^{b_j + 3s + 20} - 1`. -/
lemma Lp_le (t : ℕ) (ht : 20 ≤ t) (hs : 150 ≤ s t) (w : ℕ → ℤ)
    (hw : w = unmarked ∨ ∃ i₀ ∈ Icc 1 (hh t), w = marked i₀) (i : Fin (J t)) (p : ℕ)
    (hp : p ∈ Pset t i) :
    Lp t w p ≤ (2:ℝ) ^ (bexp t i + (3 * s t + 20)) - 1 := by
  have hh1 := hh_pos t ht
  obtain ⟨-, hbh⟩ := w_facts (hh t) hh1 w hw
  have hhR : (1:ℝ) ≤ hh t := by exact_mod_cast hh1
  have hbR : (hh t : ℝ) ≤ (bw (hh t) w : ℝ) := by exact_mod_cast hbh
  have hbpos : (0:ℝ) < bw (hh t) w := by linarith
  have hpp : p.Prime := (Finset.mem_filter.1 hp).2
  have hp2 : 2 ≤ p := hpp.two_le
  set bi := bexp t i
  set e := t + bi + 2 with he
  have hpe : p ≤ 2 ^ e := mem_Pset_le t i hp
  have hbi : bi ≤ t + 1 := bexp_le t (by omega) i i.2
  -- the sum of the Fourier coefficients
  have hsum := sum_norm_cw (hh t) w hw p hp2
  have hLp : Lp t w p = (∑ a ∈ Ico 1 p, ‖cw (hh t) w p a‖) / (bw (hh t) w : ℝ) := by
    unfold Lp cn; rw [Finset.sum_div]
  have hpR : (p : ℝ) ≤ 2 ^ e := by exact_mod_cast hpe
  have hp0 : (0:ℝ) < p := by exact_mod_cast hpp.pos
  have hlog : Real.log p ≤ e := by
    calc Real.log p ≤ Real.log ((2:ℝ) ^ e) := Real.log_le_log hp0 hpR
      _ = e * Real.log 2 := by rw [Real.log_pow]
      _ ≤ e * 1 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have := Real.log_two_lt_d9; linarith
      _ = e := by ring
  have hlog0 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
  -- natural-number core
  have hnat : 2 ^ e * (8 * t + 19) ≤ 2 ^ (bi + 3 * s t + 19) * hh t := by
    have hJ1 : 1 ≤ J t := by unfold J; omega
    have h1 : 2 ^ t ≤ 512 * (t + 1) ^ 2 * hh t :=
      le_trans (Nat.le_mul_of_pos_left _ hJ1) (h_nat t ht)
    have h2 : t + 1 < 2 ^ (s t + 1) := by unfold s; exact Nat.lt_pow_succ_log_self (by norm_num) _
    have h3 : (t + 1) ^ 3 ≤ 2 ^ (3 * s t + 3) := by
      calc (t + 1) ^ 3 ≤ (2 ^ (s t + 1)) ^ 3 := Nat.pow_le_pow_left h2.le 3
        _ = 2 ^ (3 * s t + 3) := by rw [← pow_mul]; ring_nf
    calc 2 ^ e * (8 * t + 19) = 2 ^ bi * 4 * 2 ^ t * (8 * t + 19) := by rw [he]; ring
      _ ≤ 2 ^ bi * 4 * (512 * (t + 1) ^ 2 * hh t) * (19 * (t + 1)) := by gcongr; omega
      _ = 2 ^ bi * 38912 * ((t + 1) ^ 3) * hh t := by ring
      _ ≤ 2 ^ bi * 2 ^ 16 * 2 ^ (3 * s t + 3) * hh t := by gcongr; norm_num
      _ = 2 ^ (bi + 3 * s t + 19) * hh t := by rw [← pow_add, ← pow_add]; ring_nf
  have hnatR : (2:ℝ) ^ e * (8 * t + 19) ≤ (2:ℝ) ^ (bi + 3 * s t + 19) * hh t := by exact_mod_cast hnat
  have he' : (e : ℝ) ≤ 2 * t + 3 := by
    have : e ≤ 2 * t + 3 := by omega
    exact_mod_cast this
  have hnum : ∑ a ∈ Ico 1 p, ‖cw (hh t) w p a‖ ≤ (2:ℝ) ^ (bi + 3 * s t + 19) * hh t := by
    refine hsum.trans ?_
    have : 4 * (p:ℝ) * (1 + Real.log p) + 3 * p ≤ (2:ℝ) ^ e * (8 * t + 19) := by
      have h1 : 4 * (1 + Real.log p) + 3 ≤ 8 * (t:ℝ) + 19 := by linarith
      have h2 : 0 ≤ 4 * (1 + Real.log p) + 3 := by linarith
      calc 4 * (p:ℝ) * (1 + Real.log p) + 3 * p = p * (4 * (1 + Real.log p) + 3) := by ring
        _ ≤ (2:ℝ) ^ e * (8 * t + 19) := mul_le_mul hpR h1 h2 (by positivity)
    linarith
  rw [hLp, div_le_iff₀ hbpos]
  have h2pow : (2:ℝ) ^ (bi + 3 * s t + 19) ≤ (2:ℝ) ^ (bi + (3 * s t + 20)) - 1 := by
    have : (2:ℝ) ^ (bi + (3 * s t + 20)) = 2 * 2 ^ (bi + 3 * s t + 19) := by
      rw [← pow_succ']; ring_nf
    have : (1:ℝ) ≤ 2 ^ (bi + 3 * s t + 19) := one_le_pow₀ (by norm_num)
    linarith
  calc ∑ a ∈ Ico 1 p, ‖cw (hh t) w p a‖ ≤ (2:ℝ) ^ (bi + 3 * s t + 19) * hh t := hnum
    _ ≤ (2:ℝ) ^ (bi + 3 * s t + 19) * bw (hh t) w := by gcongr
    _ ≤ ((2:ℝ) ^ (bi + (3 * s t + 20)) - 1) * bw (hh t) w := by gcongr

end Erdos452
