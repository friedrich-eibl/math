import Erdos452.Skeleton
import Mathlib.Analysis.Complex.ExponentialBounds
open Real Finset
namespace Erdos452

theorem good_of_count' (t : ℕ) (x : ℝ) (hx : OnScale t x) (ht : 1 ≤ t)
    (n i : ℕ) (T : Fin (J t) → Finset ℕ) (hT : T ∈ Tset t)
    (hn : n ∈ Nset x (hh t)) (hi : 1 ≤ i) (hih : i ≤ hh t)
    (hc : t + 1 ≤ Ncount t T n i) : Good (n + i) := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hn1, hn2⟩ := (Finset.mem_filter.1 hn).2
  have hprime : ∀ p ∈ Tunion t T, p.Prime := by
    intro p hp
    simp only [Tunion, Finset.mem_biUnion] at hp
    obtain ⟨j, -, hj⟩ := hp
    have := (Fintype.mem_piFinset.1 hT) j
    have hsub := (Finset.mem_powersetCard.1 this).1
    exact (Finset.mem_filter.1 (hsub hj)).2
  have hy0 : n + i ≠ 0 := by omega
  have hcount : Ncount t T n i ≤ ω (n + i) := by
    unfold Ncount ω
    apply Finset.card_le_card
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
    exact Nat.mem_primeFactors.2 ⟨hprime p hp1, hp2, hy0⟩
  have h2t : (4:ℝ) ≤ 2^(2^t) := by
    have : 2 ≤ 2^t := by
      calc 2 = 2^1 := by norm_num
        _ ≤ 2^t := Nat.pow_le_pow_right (by norm_num) ht
    calc (4:ℝ) = 2^2 := by norm_num
      _ ≤ 2^(2^t) := pow_le_pow_right₀ (by norm_num) this
  have hi' : (1:ℝ) ≤ i := by exact_mod_cast hi
  have hih' : (i:ℝ) ≤ hh t := by exact_mod_cast hih
  have hyx : x ≤ ((n + i : ℕ) : ℝ) := by push_cast; linarith
  have hy2x : ((n + i : ℕ) : ℝ) ≤ 2 * x := by push_cast; linarith
  set y : ℝ := ((n + i : ℕ) : ℝ) with hy
  have hy1 : (1:ℝ) < y := by linarith
  have hlogy_pos : 0 < Real.log y := Real.log_pos hy1
  have hl2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2 : Real.log 2 < 0.7 := by have := Real.log_two_lt_d9; norm_num at this ⊢; linarith
  have hlogy : Real.log y < 2^(t+1) := by
    have hy_lt : y < (2:ℝ)^(2^(t+1)+1) := by rw [pow_succ]; linarith
    have h1 : Real.log y < Real.log ((2:ℝ)^(2^(t+1)+1)) := Real.log_lt_log (by linarith) hy_lt
    rw [Real.log_pow] at h1
    have hp : (4:ℝ) ≤ 2^(t+1) := by
      calc (4:ℝ) = 2^2 := by norm_num
        _ ≤ 2^(t+1) := pow_le_pow_right₀ (by norm_num) (by omega)
    push_cast at h1
    nlinarith
  have hloglog : Real.log (Real.log y) < t + 1 := by
    have h1 : Real.log (Real.log y) < Real.log ((2:ℝ)^(t+1)) := Real.log_lt_log hlogy_pos hlogy
    rw [Real.log_pow] at h1
    push_cast at h1
    have : (0:ℝ) ≤ t + 1 := by positivity
    nlinarith
  unfold Good
  have : ((t:ℝ) + 1) ≤ (ω (n + i) : ℝ) := by exact_mod_cast (le_trans hc hcount)
  rw [← hy]
  linarith

end Erdos452
