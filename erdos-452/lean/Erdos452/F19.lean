import Erdos452.F18
import Erdos452.S2
import Erdos452.T3
/-! # Numerical estimates for Lemma 2 -/
open Real Finset
namespace Erdos452

lemma s6_bound_64 (s : ℕ) (hs : 150 ≤ s) : 64 * s ^ 6 * 3 ^ s ≤ 4 ^ s := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h1 : 150 * (k + 1) ≤ 151 * k := by omega
    have h2 : (150 * (k + 1)) ^ 6 ≤ (151 * k) ^ 6 := Nat.pow_le_pow_left h1 6
    have h3 : 3 * (k + 1) ^ 6 ≤ 4 * k ^ 6 := by
      have : 150 ^ 6 * (3 * (k + 1) ^ 6) ≤ 150 ^ 6 * (4 * k ^ 6) := by
        calc 150 ^ 6 * (3 * (k + 1) ^ 6) = 3 * (150 * (k + 1)) ^ 6 := by ring
          _ ≤ 3 * (151 * k) ^ 6 := Nat.mul_le_mul_left _ h2
          _ = (3 * 151 ^ 6) * k ^ 6 := by ring
          _ ≤ (4 * 150 ^ 6) * k ^ 6 := Nat.mul_le_mul_right _ (by norm_num)
          _ = 150 ^ 6 * (4 * k ^ 6) := by ring
      exact Nat.le_of_mul_le_mul_left this (by norm_num)
    calc 64 * (k + 1) ^ 6 * 3 ^ (k + 1) = 64 * (3 * (k + 1) ^ 6) * 3 ^ k := by ring
      _ ≤ 64 * (4 * k ^ 6) * 3 ^ k := by gcongr
      _ = 4 * (64 * k ^ 6 * 3 ^ k) := by ring
      _ ≤ 4 * 4 ^ k := Nat.mul_le_mul_left _ ih
      _ = 4 ^ (k + 1) := by ring

/-- `B = b_{J-1}` satisfies `8 B ≤ t + 1`. -/
lemma bexp_sharp (t : ℕ) (hs : 150 ≤ s t) : 8 * bexp t (J t - 1) ≤ t + 1 := by
  set S := s t with hS
  have hj : J t - 1 = S / 2 := by unfold J; omega
  have h1 : bexp t (J t - 1) = S ^ 3 * 3 ^ (S / 2) := by unfold bexp; rw [hj]
  have h2 : (8 * (S ^ 3 * 3 ^ (S / 2))) ^ 2 ≤ (2 ^ S) ^ 2 := by
    calc (8 * (S ^ 3 * 3 ^ (S / 2))) ^ 2 = 64 * S ^ 6 * 3 ^ (2 * (S / 2)) := by ring
      _ ≤ 64 * S ^ 6 * 3 ^ S := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
      _ ≤ 4 ^ S := s6_bound_64 S hs
      _ = (2 ^ S) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h3 : 8 * (S ^ 3 * 3 ^ (S / 2)) ≤ 2 ^ S := (Nat.pow_le_pow_iff_left (by norm_num)).1 h2
  have h4 : 2 ^ S ≤ t + 1 := by rw [hS]; unfold s; exact Nat.pow_log_le_self 2 (by omega)
  rw [h1]; omega

lemma bexp_mono (t : ℕ) {i j : ℕ} (h : i ≤ j) : bexp t i ≤ bexp t j := by
  unfold bexp; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) h)

lemma geom_bexp (t j : ℕ) : 2 * ∑ i ∈ range j, bexp t i + s t ^ 3 = bexp t j := by
  induction j with
  | zero => simp [bexp]
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add]
    have : bexp t (k + 1) = 3 * bexp t k := by unfold bexp; ring
    omega

lemma Jk_le (t : ℕ) (hs : 10 ≤ s t) : J t * (3 * s t + 20) + 1 ≤ s t ^ 3 := by
  have hJ : 2 * J t ≤ s t + 2 := by unfold J; omega
  have : 2 * (J t * (3 * s t + 20)) ≤ (s t + 2) * (3 * s t + 20) := by nlinarith
  have h1 : 10 * s t ^ 2 ≤ s t ^ 3 := by
    calc 10 * s t ^ 2 ≤ s t * s t ^ 2 := Nat.mul_le_mul_right _ hs
      _ = s t ^ 3 := by ring
  have h2 : 10 * s t ≤ s t ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hs
  nlinarith

lemma cube_le_pow (m : ℕ) (hm : 20 ≤ m) : 8 * m ^ 3 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h1 : (k + 1) ^ 3 ≤ 2 * k ^ 3 := by
      have : 20 * k ^ 2 ≤ k ^ 3 := by
        calc 20 * k ^ 2 ≤ k * k ^ 2 := Nat.mul_le_mul_right _ hk
          _ = k ^ 3 := by ring
      have h3 : 20 * k ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hk
      nlinarith
    calc 8 * (k + 1) ^ 3 ≤ 8 * (2 * k ^ 3) := by gcongr
      _ = 2 * (8 * k ^ 3) := by ring
      _ ≤ 2 * 2 ^ k := by gcongr
      _ = 2 ^ (k + 1) := by ring

/-- Large-case numerics: `8 M J 2^{m ∑_{i<j}(b_i+κ₀)} ≤ 2^{b_j m}`. -/
lemma large_num (t : ℕ) (ht : 20 ≤ t) (hs : 10 ≤ s t) (j : ℕ) (hj : j < J t)
    (hmJ : J t ≤ m t) (hm20 : 20 ≤ m t) :
    8 * M t * J t * 2 ^ (∑ i ∈ range j, (bexp t i + (3 * s t + 20)) * m t) ≤ 2 ^ (bexp t j * m t) := by
  have hg := geom_bexp t j
  have hk := Jk_le t hs
  have hjk : j * (3 * s t + 20) ≤ J t * (3 * s t + 20) := Nat.mul_le_mul_right _ hj.le
  have hsum : ∑ i ∈ range j, (bexp t i + (3 * s t + 20)) * m t
      = (∑ i ∈ range j, bexp t i + j * (3 * s t + 20)) * m t := by
    rw [← Finset.sum_mul, Finset.sum_add_distrib]; simp
  have hexp : (∑ i ∈ range j, bexp t i + j * (3 * s t + 20)) * m t + m t ≤ bexp t j * m t := by
    have : ∑ i ∈ range j, bexp t i + j * (3 * s t + 20) + 1 ≤ bexp t j := by omega
    nlinarith
  have h8 : 8 * M t * J t ≤ 2 ^ m t := by
    have : 8 * M t * J t ≤ 8 * m t ^ 3 := by
      unfold M
      have := Nat.mul_le_mul hmJ hmJ
      calc 8 * (J t * m t) * J t = 8 * (J t * J t) * m t := by ring
        _ ≤ 8 * (m t * m t) * m t := by gcongr
        _ = 8 * m t ^ 3 := by ring
    exact this.trans (cube_le_pow _ hm20)
  rw [hsum]
  calc 8 * M t * J t * 2 ^ ((∑ i ∈ range j, bexp t i + j * (3 * s t + 20)) * m t)
      ≤ 2 ^ m t * 2 ^ ((∑ i ∈ range j, bexp t i + j * (3 * s t + 20)) * m t) := by gcongr
    _ = 2 ^ ((∑ i ∈ range j, bexp t i + j * (3 * s t + 20)) * m t + m t) := by rw [← pow_add, add_comm]
    _ ≤ 2 ^ (bexp t j * m t) := Nat.pow_le_pow_right (by norm_num) hexp

/-- Basic facts about `m`. -/
lemma m_facts (t : ℕ) (ht : 20 ≤ t) :
    16 * (t + 1) * m t ≤ 2 ^ t ∧ 2 ^ t ≤ 32 * (t + 1) * m t ∧ t + 1 ≤ m t := by
  have hpow := pow_ge_sq t ht
  have hb1 : 0 < 16 * (t + 1) := by positivity
  have hm := Nat.lt_mul_div_succ (2 ^ t) hb1
  have h1 : m t * (16 * (t + 1)) ≤ 2 ^ t := Nat.div_mul_le_self _ _
  have hm1 : 1 ≤ m t := by
    unfold m; apply (Nat.le_div_iff_mul_le hb1).2; nlinarith
  have hm2 : 2 ^ t ≤ 32 * (t + 1) * m t := by unfold m at *; nlinarith
  refine ⟨by linarith, hm2, ?_⟩
  nlinarith

end Erdos452
