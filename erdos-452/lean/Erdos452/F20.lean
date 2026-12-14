import Erdos452.F19
/-! # Remaining size estimates for Lemma 2 -/
open Real Finset
namespace Erdos452

open Classical

/-- Exponent of `Ym = 4 Y_{J-1}`. -/
def Eexp (t : ℕ) : ℕ := t + bexp t (J t - 1) + 2

lemma mem_Pset_le (t : ℕ) (i : Fin (J t)) {p : ℕ} (hp : p ∈ Pset t i) : p ≤ 2 ^ (t + bexp t i + 2) := by
  have := (Finset.mem_Ioc.1 (Finset.mem_filter.1 hp).1).2
  unfold Y at this
  calc p ≤ 4 * 2 ^ (t + bexp t i) := this
    _ = 2 ^ (t + bexp t i + 2) := by ring

lemma Pall_le (t : ℕ) {p : ℕ} (hp : p ∈ Pall t) : p ≤ 2 ^ Eexp t := by
  obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hp
  refine (mem_Pset_le t i hi).trans (Nat.pow_le_pow_right (by norm_num) ?_)
  unfold Eexp
  have := bexp_mono t (show (i : ℕ) ≤ J t - 1 by have := i.2; omega)
  omega

lemma card_Pall_le (t : ℕ) (ht : 1 ≤ t) : (Pall t).card ≤ 2 ^ (2 * Eexp t) := by
  unfold Pall
  refine Finset.card_biUnion_le.trans ?_
  have h1 : ∀ i : Fin (J t), (Pset t i).card ≤ 2 ^ Eexp t := by
    intro i
    calc (Pset t i).card ≤ (Ioc (Y t i) (4 * Y t i)).card := Finset.card_filter_le _ _
      _ ≤ 4 * Y t i := by simp
      _ = 2 ^ (t + bexp t i + 2) := by unfold Y; ring
      _ ≤ 2 ^ Eexp t := by
          apply Nat.pow_le_pow_right (by norm_num)
          unfold Eexp
          have := bexp_mono t (show (i : ℕ) ≤ J t - 1 by have := i.2; omega)
          omega
  calc ∑ i : Fin (J t), (Pset t i).card ≤ ∑ _i : Fin (J t), 2 ^ Eexp t := Finset.sum_le_sum fun i _ => h1 i
    _ = J t * 2 ^ Eexp t := by simp
    _ ≤ 2 ^ Eexp t * 2 ^ Eexp t := by
        apply Nat.mul_le_mul_right
        have h2 := J_le t ht
        have h3 : t + 1 ≤ 2 ^ Eexp t := by
          have : t + 1 < 2 ^ (t + 1) := Nat.lt_two_pow_self
          have : 2 ^ (t + 1) ≤ 2 ^ Eexp t := Nat.pow_le_pow_right (by norm_num) (by unfold Eexp; omega)
          omega
        omega
    _ = 2 ^ (2 * Eexp t) := by ring

lemma card_Nset_ge (t : ℕ) (ht : 1 ≤ t) (x : ℝ) (hx : OnScale t x) :
    2 ^ (2 ^ t - 1) ≤ (Nset x (hh t)).card := by
  obtain ⟨hx1, -⟩ := hx
  have hx0 : 0 ≤ x := le_trans (by positivity) hx1
  rw [Nset_Ico x hx0, Nat.card_Ico]
  set X := ⌊x⌋₊
  have hX : 2 ^ (2 ^ t) ≤ X := by
    apply Nat.le_floor; push_cast; exact hx1
  have hc : ⌈x⌉₊ ≤ X + 1 := Nat.ceil_le_floor_add_one x
  have hf : 2 * X ≤ ⌊2 * x⌋₊ := by
    apply Nat.le_floor; push_cast
    have := Nat.floor_le hx0; linarith
  have hh := hh_lt t ht
  have h1 : 2 ^ t ≤ 2 ^ (2 ^ t - 1) := Nat.pow_le_pow_right (by norm_num)
    (by have : t < 2 ^ t := Nat.lt_two_pow_self; omega)
  have h2 : 2 ^ (2 ^ t) = 2 * 2 ^ (2 ^ t - 1) := by
    rw [← pow_succ']; congr 1; have : 0 < 2 ^ t := by positivity
    omega
  omega

/-- The count condition for the spacing argument. -/
lemma hcount_num (t : ℕ) (ht : 20 ≤ t) (hs : 150 ≤ s t) (x : ℝ) (hx : OnScale t x) :
    (2 * m t + 1) * (Pall t).card ^ (2 * m t) * (2 ^ Eexp t) ^ (2 * m t) * (2 ^ Eexp t) ^ (4 * m t)
      ≤ (Nset x (hh t)).card := by
  obtain ⟨hm1, -, hm3⟩ := m_facts t ht
  have hB := bexp_sharp t hs
  set E := Eexp t with hE
  have h1 : 2 * m t + 1 ≤ 2 ^ (m t * E) := by
    have : 2 * m t + 1 < 2 ^ (2 * m t + 1) := Nat.lt_two_pow_self
    have h2 : 2 ^ (2 * m t + 1) ≤ 2 ^ (m t * E) := by
      apply Nat.pow_le_pow_right (by norm_num)
      have : 3 ≤ E := by unfold E Eexp; omega
      nlinarith
    omega
  have h2 : (Pall t).card ^ (2 * m t) ≤ 2 ^ (4 * m t * E) := by
    calc (Pall t).card ^ (2 * m t) ≤ (2 ^ (2 * E)) ^ (2 * m t) :=
          Nat.pow_le_pow_left (card_Pall_le t (by omega)) _
      _ = 2 ^ (4 * m t * E) := by rw [← pow_mul]; ring_nf
  have hexp : 11 * (m t * E) ≤ 2 ^ t - 1 := by
    have h8E : 8 * E ≤ 10 * (t + 1) := by unfold E Eexp; omega
    have hP : 128 ≤ 2 ^ t := by
      calc 128 = 2 ^ 7 := by norm_num
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 88 * (m t * E) ≤ 110 * (m t * (t + 1)) := by nlinarith
    have h4 : 16 * (m t * (t + 1)) ≤ 2 ^ t := by nlinarith
    omega
  calc (2 * m t + 1) * (Pall t).card ^ (2 * m t) * (2 ^ E) ^ (2 * m t) * (2 ^ E) ^ (4 * m t)
      ≤ 2 ^ (m t * E) * 2 ^ (4 * m t * E) * (2 ^ E) ^ (2 * m t) * (2 ^ E) ^ (4 * m t) := by gcongr
    _ = 2 ^ (11 * (m t * E)) := by
        rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]; congr 1; ring
    _ ≤ 2 ^ (2 ^ t - 1) := Nat.pow_le_pow_right (by norm_num) hexp
    _ ≤ _ := card_Nset_ge t (by omega) x hx

/-- Small-case numerics. -/
lemma small_num (t : ℕ) (ht : 20 ≤ t) (hs : 150 ≤ s t) (x : ℝ) (hx : OnScale t x) :
    4 * M t * (2 ^ Eexp t) ^ m t * 2 ^ (∑ i ∈ range (J t), (bexp t i + (3 * s t + 20)) * m t)
      ≤ (Nset x (hh t)).card := by
  obtain ⟨hm1, -, hm3⟩ := m_facts t ht
  have hB := bexp_sharp t hs
  have hg := geom_bexp t (J t)
  have hk := Jk_le t (by omega)
  have hJ1 : 1 ≤ J t := by unfold J; omega
  have hBJ : bexp t (J t) = 3 * bexp t (J t - 1) := by
    unfold bexp
    rw [show J t = (J t - 1) + 1 by omega, pow_succ]; simp; ring
  have hS3 : s t ^ 3 ≤ bexp t (J t - 1) := by
    unfold bexp; exact Nat.le_mul_of_pos_right _ (by positivity)
  set B := bexp t (J t - 1)
  set SB := ∑ i ∈ range (J t), bexp t i
  have hsum : ∑ i ∈ range (J t), (bexp t i + (3 * s t + 20)) * m t = (SB + J t * (3 * s t + 20)) * m t := by
    rw [← Finset.sum_mul, Finset.sum_add_distrib]; simp [SB]
  have hM : 4 * M t ≤ 2 ^ t := by
    unfold M
    have := J_le t (by omega)
    have : J t * m t ≤ (t + 1) * m t := Nat.mul_le_mul_right _ this
    nlinarith
  -- exponent bound
  have hbr : 16 * (Eexp t + SB + J t * (3 * s t + 20)) ≤ 24 * (t + 1) := by
    unfold Eexp; omega
  have hexp : t + (Eexp t * m t + (SB + J t * (3 * s t + 20)) * m t) ≤ 2 ^ t - 1 := by
    have e1 : Eexp t * m t + (SB + J t * (3 * s t + 20)) * m t
        = (Eexp t + SB + J t * (3 * s t + 20)) * m t := by ring
    rw [e1]
    have h2 : 16 * ((Eexp t + SB + J t * (3 * s t + 20)) * m t) ≤ 24 * ((t + 1) * m t) := by nlinarith
    have h3 : 16 * ((t + 1) * m t) ≤ 2 ^ t := by nlinarith
    have hP : 2 ^ 20 ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht
    have ht2 : 16 * t + 16 ≤ 2 ^ t := by
      have := pow_ge_sq t ht; nlinarith
    omega
  rw [hsum]
  calc 4 * M t * (2 ^ Eexp t) ^ m t * 2 ^ ((SB + J t * (3 * s t + 20)) * m t)
      ≤ 2 ^ t * (2 ^ Eexp t) ^ m t * 2 ^ ((SB + J t * (3 * s t + 20)) * m t) := by gcongr
    _ = 2 ^ (t + (Eexp t * m t + (SB + J t * (3 * s t + 20)) * m t)) := by
        rw [← pow_mul, pow_add, pow_add]; ring
    _ ≤ 2 ^ (2 ^ t - 1) := Nat.pow_le_pow_right (by norm_num) hexp
    _ ≤ _ := card_Nset_ge t (by omega) x hx

end Erdos452
