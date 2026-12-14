import Erdos452.S1
open Real Finset
namespace Erdos452

lemma s6_bound (s : ℕ) (hs : 100 ≤ s) : s ^ 6 * 3 ^ s ≤ 4 ^ s := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h1 : 100 * (k + 1) ≤ 101 * k := by omega
    have h2 : (100 * (k + 1)) ^ 6 ≤ (101 * k) ^ 6 := Nat.pow_le_pow_left h1 6
    have h3 : 3 * (k + 1) ^ 6 ≤ 4 * k ^ 6 := by
      have : 100 ^ 6 * (3 * (k + 1) ^ 6) ≤ 100 ^ 6 * (4 * k ^ 6) := by
        calc 100 ^ 6 * (3 * (k + 1) ^ 6) = 3 * (100 * (k + 1)) ^ 6 := by ring
          _ ≤ 3 * (101 * k) ^ 6 := Nat.mul_le_mul_left _ h2
          _ = (3 * 101 ^ 6) * k ^ 6 := by ring
          _ ≤ (4 * 100 ^ 6) * k ^ 6 := Nat.mul_le_mul_right _ (by norm_num)
          _ = 100 ^ 6 * (4 * k ^ 6) := by ring
      exact Nat.le_of_mul_le_mul_left this (by norm_num)
    calc (k + 1) ^ 6 * 3 ^ (k + 1) = (3 * (k + 1) ^ 6) * 3 ^ k := by ring
      _ ≤ (4 * k ^ 6) * 3 ^ k := Nat.mul_le_mul_right _ h3
      _ = 4 * (k ^ 6 * 3 ^ k) := by ring
      _ ≤ 4 * 4 ^ k := Nat.mul_le_mul_left _ ih
      _ = 4 ^ (k + 1) := by ring

lemma bexp_le (t : ℕ) (hs : 100 ≤ s t) (j : ℕ) (hj : j < J t) : bexp t j ≤ t + 1 := by
  set S := s t with hS
  have hjS : j ≤ S / 2 := by unfold J at hj; omega
  have h1 : bexp t j ≤ S ^ 3 * 3 ^ (S / 2) := by
    unfold bexp; rw [← hS]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hjS)
  have h2 : (S ^ 3 * 3 ^ (S / 2)) ^ 2 ≤ (2 ^ S) ^ 2 := by
    calc (S ^ 3 * 3 ^ (S / 2)) ^ 2 = S ^ 6 * 3 ^ (2 * (S / 2)) := by ring
      _ ≤ S ^ 6 * 3 ^ S := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
      _ ≤ 4 ^ S := s6_bound S hs
      _ = (2 ^ S) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h3 : S ^ 3 * 3 ^ (S / 2) ≤ 2 ^ S := (Nat.pow_le_pow_iff_left (by norm_num)).1 h2
  have h4 : 2 ^ S ≤ t + 1 := by rw [hS]; unfold s; exact Nat.pow_log_le_self 2 (by omega)
  omega

theorem supply' : ∃ t₀ : ℕ, ∀ t ≥ t₀, ∀ j < J t,
    m t ≤ (Pset t j).card ∧ m t * 2 ^ bexp t j ≤ (Pset t j).card := by
  refine ⟨2 ^ 100, fun t ht j hj => ?_⟩
  have hs : 100 ≤ s t := by
    unfold s
    exact Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hb := bexp_le t hs j hj
  have ht23 : 23 ≤ t := by
    have : 100 < 2 ^ 100 := Nat.lt_two_pow_self
    omega
  set b := bexp t j
  have hY : 50 ^ 4 ≤ Y t j := by
    unfold Y
    calc 50 ^ 4 ≤ 2 ^ 23 := by norm_num
      _ ≤ 2 ^ (t + b) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hc := primes_in_range_lower (Y t j) hY
  have hcard : (Pset t j).card = ((Ioc (Y t j) (4 * Y t j)).filter Nat.Prime).card := rfl
  rw [← hcard] at hc
  -- log(4Y) ≤ 16(t+1)
  have hlog : Real.log (4 * (Y t j : ℝ)) ≤ 16 * ((t:ℝ) + 1) := by
    have e : (4 * (Y t j : ℝ)) = 2 ^ (t + b + 2) := by unfold Y; push_cast; ring
    rw [e, Real.log_pow]
    have hl2 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9; norm_num at this ⊢; linarith
    have hb' : (b:ℝ) ≤ t + 1 := by exact_mod_cast hb
    push_cast
    have : (0:ℝ) ≤ t + b + 2 := by positivity
    nlinarith
  have hcR : (Y t j : ℝ) ≤ 16 * ((t:ℝ) + 1) * (Pset t j).card := by
    calc (Y t j : ℝ) ≤ Real.log (4 * Y t j) * (Pset t j).card := hc
      _ ≤ 16 * ((t:ℝ) + 1) * (Pset t j).card := by gcongr
  have hcN : Y t j ≤ 16 * (t + 1) * (Pset t j).card := by exact_mod_cast hcR
  have hm : m t * (16 * (t + 1)) ≤ 2 ^ t := Nat.div_mul_le_self _ _
  have hmb : m t * 2 ^ b * (16 * (t + 1)) ≤ Y t j := by
    unfold Y
    calc m t * 2 ^ b * (16 * (t + 1)) = m t * (16 * (t + 1)) * 2 ^ b := by ring
      _ ≤ 2 ^ t * 2 ^ b := Nat.mul_le_mul_right _ hm
      _ = 2 ^ (t + b) := by ring
  have hfin : m t * 2 ^ b ≤ (Pset t j).card := by
    have : m t * 2 ^ b * (16 * (t + 1)) ≤ (Pset t j).card * (16 * (t + 1)) := by
      calc _ ≤ Y t j := hmb
        _ ≤ 16 * (t + 1) * (Pset t j).card := hcN
        _ = (Pset t j).card * (16 * (t + 1)) := by ring
    exact Nat.le_of_mul_le_mul_right this (by positivity)
  refine ⟨le_trans (Nat.le_mul_of_pos_right _ (by positivity)) hfin, hfin⟩

end Erdos452
