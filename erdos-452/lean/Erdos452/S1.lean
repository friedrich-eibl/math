import Erdos452.R1
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
open Real Finset
namespace Erdos452

/-- `log y < 4 · √(√y)` for `y > 0`. -/
lemma log_lt_four_sqrt_sqrt {y : ℝ} (hy : 0 < y) : Real.log y < 4 * √(√y) := by
  set z := √(√y) with hz
  have hz0 : 0 < z := Real.sqrt_pos.2 (Real.sqrt_pos.2 hy)
  have hy4 : y = z ^ 4 := by
    rw [hz, show (4:ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hy.le]
  rw [hy4, Real.log_pow]
  have := Real.log_le_sub_one_of_pos hz0
  push_cast; linarith

/-- Chebyshev-type count: for large `Y`, `Y ≤ log(4Y) · #{primes in (Y, 4Y]}`. -/
theorem primes_in_range_lower (Y : ℕ) (hY : 50 ^ 4 ≤ Y) :
    (Y : ℝ) ≤ Real.log (4 * Y) * (((Ioc Y (4 * Y)).filter Nat.Prime).card : ℝ) := by
  set F := (Ioc Y (4 * Y)).filter Nat.Prime with hF
  -- θ(4Y) = θ(Y) + ∑_{p ∈ F} log p
  have hsplit : Chebyshev.theta ((4 * Y : ℕ) : ℝ) = Chebyshev.theta (Y : ℝ) + ∑ p ∈ F, Real.log p := by
    simp only [Chebyshev.theta, Nat.floor_natCast]
    rw [← Finset.sum_union]
    · apply Finset.sum_congr _ (fun _ _ => rfl)
      ext p; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_union, hF]
      constructor
      · rintro ⟨⟨h1, h2⟩, hp⟩
        by_cases hpY : p ≤ Y
        · exact Or.inl ⟨⟨h1, hpY⟩, hp⟩
        · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
      · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
        · exact ⟨⟨h1, by omega⟩, hp⟩
        · exact ⟨⟨by omega, h2⟩, hp⟩
    · rw [Finset.disjoint_left]
      intro p hp hp'
      simp only [Finset.mem_filter, Finset.mem_Ioc, hF] at hp hp'
      omega
  have hYr : (50:ℝ) ^ 4 ≤ Y := by exact_mod_cast hY
  have hY0 : (0:ℝ) < Y := lt_of_lt_of_le (by norm_num) hYr
  have hlo := Chebyshev.theta_ge (4 * Y)
  have hup := Chebyshev.theta_le_log4_mul_x (x := (Y:ℝ)) hY0.le
  have hsumF : ∑ p ∈ F, Real.log p ≤ F.card * Real.log (4 * Y) := by
    have : ∀ p ∈ F, Real.log p ≤ Real.log (4 * Y) := by
      intro p hp
      simp only [hF, Finset.mem_filter, Finset.mem_Ioc] at hp
      apply Real.log_le_log (by exact_mod_cast (show 0 < p by omega))
      exact_mod_cast hp.1.2
    calc ∑ p ∈ F, Real.log p ≤ ∑ _p ∈ F, Real.log (4 * Y) := Finset.sum_le_sum this
      _ = F.card * Real.log (4 * Y) := by simp
  -- elementary bounds in terms of z = √√Y
  set z := √(√(Y:ℝ)) with hz
  have hz0 : 0 < z := Real.sqrt_pos.2 (Real.sqrt_pos.2 hY0)
  have hsq : √(Y:ℝ) = z ^ 2 := by rw [hz, Real.sq_sqrt (Real.sqrt_nonneg _)]
  have hY4 : (Y:ℝ) = z ^ 4 := by
    rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, ← hsq, Real.sq_sqrt hY0.le]
  have hz50 : 50 ≤ z := by
    by_contra hlt; push Not at hlt
    have : z ^ 4 < 50 ^ 4 := pow_lt_pow_left₀ hlt hz0.le (by norm_num)
    linarith
  have hl2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hl2' : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hl4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hlogz : Real.log z ≤ z - 1 := Real.log_le_sub_one_of_pos hz0
  have hlogY : Real.log (Y:ℝ) = 4 * Real.log z := by rw [hY4, Real.log_pow]; norm_num
  have hlog4Y : Real.log (4 * (Y:ℝ)) ≤ 4 * z := by
    rw [Real.log_mul (by norm_num) hY0.ne', hlogY, hl4]; linarith
  have hlog4Y1 : Real.log (4 * (Y:ℝ) + 1) ≤ 5 * z := by
    have : Real.log (4 * (Y:ℝ) + 1) ≤ Real.log (5 * Y) :=
      Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_mul (by norm_num) hY0.ne', hlogY] at this
    have h5 : Real.log 5 ≤ 5 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    linarith
  have hsqrt4Y : √(4 * (Y:ℝ)) = 2 * z ^ 2 := by
    rw [Real.sqrt_mul (by norm_num), hsq, show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlog4Ypos : 0 ≤ Real.log (4 * (Y:ℝ)) := Real.log_nonneg (by linarith)
  push_cast at hlo hsplit
  rw [hsqrt4Y] at hlo
  -- combine
  have key : (Y:ℝ) ≤ ∑ p ∈ F, Real.log p := by
    have h1 : 2 * (2 * z ^ 2) * Real.log (4 * Y) ≤ 2 * (2 * z ^ 2) * (4 * z) :=
      mul_le_mul_of_nonneg_left hlog4Y (by positivity)
    rw [hl4] at hup
    have hz3 : 0 ≤ z ^ 3 := by positivity
    nlinarith
  calc (Y:ℝ) ≤ ∑ p ∈ F, Real.log p := key
    _ ≤ F.card * Real.log (4 * Y) := hsumF
    _ = Real.log (4 * Y) * F.card := by ring

end Erdos452
