import Erdos452.T1
import Erdos452.T2
import Erdos452.T3
import Erdos452.R5
open Real Finset
namespace Erdos452

theorem lowerBound_main : LowerBoundStatement := by
  obtain ⟨t1, hred⟩ := reduction'
  obtain ⟨t2, hsize⟩ := h_large'
  set T0 := max (max t1 t2) 20 with hT0
  refine ⟨(2:ℝ) ^ (2 ^ T0), fun x hx => ?_⟩
  have h4 : (4:ℝ) ≤ x := by
    have : (2:ℕ) ≤ 2 ^ T0 := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ T0 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : (4:ℝ) ≤ (2:ℝ) ^ (2 ^ T0) := by
      calc (4:ℝ) = 2 ^ 2 := by norm_num
        _ ≤ (2:ℝ) ^ (2 ^ T0) := pow_le_pow_right₀ (by norm_num) this
    linarith
  obtain ⟨t, hs⟩ := onScale_exists' x h4
  have htT : T0 ≤ t := by
    have h1 : (2:ℝ) ^ (2 ^ T0) < (2:ℝ) ^ (2 ^ (t + 1)) := lt_of_le_of_lt hx hs.2
    have h2 : 2 ^ T0 < 2 ^ (t + 1) := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).1 h1
    have h3 : T0 < t + 1 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 (by exact_mod_cast h2)
    omega
  obtain ⟨n, hn, T, hT, hcount⟩ := hred t (by omega) x hs
  refine ⟨hh t, ⟨n, (Finset.mem_filter.1 hn).2.1, (Finset.mem_filter.1 hn).2.2, ?_⟩, ?_⟩
  · intro i hi hih
    exact good_of_count' t x hs (by omega) n i T hT hn hi hih (hcount i hi hih)
  · have hA := hsize t (by omega) x hs
    have hxpos : 0 < x := by linarith
    have hlx : 1 < Real.log x := by
      have : Real.exp 1 < 4 := by
        have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith
      rw [Real.lt_log_iff_exp_lt hxpos]; linarith
    have hL : 0 < Real.log (Real.log x) := Real.log_pos hlx
    have hL2 : 0 < (Real.log (Real.log x)) ^ 2 := by positivity
    rw [div_le_iff₀ hL2]
    nlinarith

end Erdos452
