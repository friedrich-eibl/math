import Erdos452.F21
/-! # Lemma 2 (averaging) -/
open Real Finset
namespace Erdos452

open Classical

lemma large_real (M N T P D J : ℝ) (hM : 0 ≤ M) (hN : 0 ≤ N) (hT : 0 ≤ T) (hP : 0 ≤ P) (hD : 0 < D)
    (hJ : 0 < J) (h : 8 * M * J * P ≤ D) :
    2 * M * (2 * N / D * (T * P)) ≤ N * T / (2 * J) := by
  rw [div_mul_eq_mul_div, mul_div_assoc', le_div_iff₀ (by positivity), div_mul_eq_mul_div,
    div_le_iff₀ hD]
  have hNT : 0 ≤ N * T := mul_nonneg hN hT
  nlinarith [mul_le_mul_of_nonneg_left h hNT]

theorem averaging' : ∃ t₀ : ℕ, ∀ t ≥ t₀, ∀ x : ℝ, OnScale t x →
    ∀ w : ℕ → ℤ, (w = unmarked ∨ ∃ i₀ ∈ Icc 1 (hh t), w = marked i₀) →
    2 * (M t : ℤ) * ∑ u ∈ Icc 1 (M t), |(Dpoly t x w).coeff u|
      ≤ ((Nset x (hh t)).card * (Tset t).card : ℤ) * bw (hh t) w ^ (M t) := by
  obtain ⟨ts, hsup0⟩ := supply'
  refine ⟨max ts (2 ^ 150), fun t ht x hx w hw => ?_⟩
  have hs : 150 ≤ s t := by
    unfold s; exact Nat.le_log_of_pow_le (by norm_num) (by omega)
  have ht20 : 20 ≤ t := by
    have : 150 < 2 ^ 150 := Nat.lt_two_pow_self
    omega
  have ht1 : 1 ≤ t := by omega
  have hsup : ∀ i < J t, m t * 2 ^ bexp t i ≤ (Pset t i).card := fun i hi => (hsup0 t (by omega) i hi).2
  obtain ⟨hm16, -, hm3⟩ := m_facts t ht20
  have hm1 : 1 ≤ m t := by omega
  have hh1 := hh_pos t ht20
  obtain ⟨hw0, hbh⟩ := w_facts (hh t) hh1 w hw
  have hb : 0 < bw (hh t) w := by have : (1:ℤ) ≤ hh t := by exact_mod_cast hh1
                                  linarith
  have hx0 : 0 ≤ x := le_trans (by positivity) hx.1
  have hJ1 : 1 ≤ J t := by unfold J; omega
  -- auxiliary facts
  have hNge := card_Nset_ge t ht1 x hx
  have hN : 0 < (Nset x (hh t)).card := lt_of_lt_of_le (by positivity) hNge
  have hP : 1 ≤ (Pall t).card := by
    have h0 : Pset t 0 ⊆ Pall t := by
      intro p hp; exact Finset.mem_biUnion.2 ⟨⟨0, hJ1⟩, Finset.mem_univ _, hp⟩
    have := (hsup0 t (by omega) 0 hJ1).1
    exact le_trans (by omega) (Finset.card_le_card h0)
  set E := Eexp t
  have hYm : ∀ p ∈ Pall t, p ≤ 2 ^ E := fun p hp => Pall_le t hp
  have hYm1 : 1 ≤ 2 ^ E := Nat.one_le_two_pow
  set κ0 := 3 * s t + 20
  set Φ : ℕ → ℝ := fun i => (2:ℝ) ^ (bexp t i + κ0) - 1 with hΦdef
  have hΦ : ∀ i : Fin (J t), ∀ p ∈ Pset t i, Lp t w p ≤ Φ i := fun i p hp => Lp_le t ht20 hs w hw i p hp
  have hmain := conf_total t ht1 x hx0 w hb hw0 (2 ^ E) hYm hYm1 hP hN
    (hcount_num t ht20 hs x hx) Φ hΦ hsup hm1
  have hcoef := coeff_to_conf t ht1 x w hb
  -- products as powers of two
  have hprod : ∀ j ≤ J t, ∏ i ∈ (univ : Finset (Fin (J t))).filter (fun i : Fin (J t) => (i : ℕ) < j),
      (1 + Φ (i : ℕ)) ^ (m t) = ((2 ^ (∑ i ∈ range j, (bexp t i + κ0) * m t) : ℕ) : ℝ) := by
    intro j hj
    rw [prod_fin_filter t j hj (fun i => (1 + Φ i) ^ (m t))]
    push_cast
    rw [← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_congr rfl; intro i _
    simp only [hΦdef]; rw [add_sub_cancel, ← pow_mul]
  rw [hprod (J t) le_rfl] at hmain
  set NR : ℝ := ((Nset x (hh t)).card : ℝ) with hNRd
  set TR : ℝ := ((Tset t).card : ℝ) with hTRd
  set MR : ℝ := (M t : ℝ) with hMRd
  have hNR : 0 ≤ NR := Nat.cast_nonneg _
  have hTR : 0 ≤ TR := Nat.cast_nonneg _
  have hMR : 0 ≤ MR := Nat.cast_nonneg _
  -- small part
  have hsmall : 2 * MR * (((2 ^ E : ℕ) : ℝ) ^ (m t) *
      (TR * ((2 ^ (∑ i ∈ range (J t), (bexp t i + κ0) * m t) : ℕ) : ℝ))) ≤ NR * TR / 2 := by
    have := small_num t ht20 hs x hx
    have h' : 4 * MR * ((2 ^ E : ℕ) : ℝ) ^ (m t) * ((2 ^ (∑ i ∈ range (J t), (bexp t i + κ0) * m t) : ℕ) : ℝ)
        ≤ NR := by rw [hMRd, hNRd]; exact_mod_cast this
    nlinarith [mul_le_mul_of_nonneg_left h' hTR]
  -- large part
  have hlarge : 2 * MR * ∑ j ∈ range (J t), 2 * NR / (2 : ℝ) ^ (bexp t j * m t) *
      (TR * ∏ i ∈ (univ : Finset (Fin (J t))).filter (fun i : Fin (J t) => (i : ℕ) < j),
        (1 + Φ (i : ℕ)) ^ (m t)) ≤ NR * TR / 2 := by
    rw [Finset.mul_sum]
    calc _ ≤ ∑ j ∈ range (J t), NR * TR / (2 * (J t : ℝ)) := by
          apply Finset.sum_le_sum; intro j hj
          rw [Finset.mem_range] at hj
          rw [hprod j hj.le]
          apply large_real _ _ _ _ _ _ hMR hNR hTR (by positivity) (by positivity)
            (by exact_mod_cast (show 0 < J t by omega))
          have := large_num t ht20 (by omega) j hj (by have := J_le t ht1; omega) (by omega)
          rw [hMRd]; exact_mod_cast this
      _ = NR * TR / 2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have : (0:ℝ) < J t := by exact_mod_cast (show 0 < J t by omega)
          field_simp
  -- combine
  have hbM : (0:ℝ) ≤ (bw (hh t) w : ℝ) ^ (M t) := pow_nonneg (by exact_mod_cast hb.le) _
  have hX := hmain
  have key : (2 * (M t : ℤ) * ∑ u ∈ Icc 1 (M t), |(Dpoly t x w).coeff u| : ℝ)
      ≤ (NR * TR) * (bw (hh t) w : ℝ) ^ (M t) := by
    push_cast
    have h1 : 2 * MR * ((∑ u ∈ Icc 1 (M t), |(Dpoly t x w).coeff u| : ℤ) : ℝ)
        ≤ 2 * MR * ((bw (hh t) w : ℝ) ^ (M t) *
          ∑ S ∈ (Pall t).powerset.filter (fun S => S.Nonempty), (kap t S : ℝ) * Phc t x w S) :=
      mul_le_mul_of_nonneg_left hcoef (by positivity)
    push_cast at h1
    have h2 : 2 * MR * ∑ S ∈ (Pall t).powerset.filter (fun S => S.Nonempty), (kap t S : ℝ) * Phc t x w S
        ≤ NR * TR := by
      have := mul_le_mul_of_nonneg_left hX (show 0 ≤ 2 * MR by positivity)
      rw [mul_add] at this
      push_cast at this hsmall
      linarith
    calc _ ≤ 2 * MR * ((bw (hh t) w : ℝ) ^ (M t) *
          ∑ S ∈ (Pall t).powerset.filter (fun S => S.Nonempty), (kap t S : ℝ) * Phc t x w S) := h1
      _ = (bw (hh t) w : ℝ) ^ (M t) * (2 * MR *
          ∑ S ∈ (Pall t).powerset.filter (fun S => S.Nonempty), (kap t S : ℝ) * Phc t x w S) := by ring
      _ ≤ (bw (hh t) w : ℝ) ^ (M t) * (NR * TR) := mul_le_mul_of_nonneg_left h2 hbM
      _ = _ := by ring
  have : ((2 * (M t : ℤ) * ∑ u ∈ Icc 1 (M t), |(Dpoly t x w).coeff u| : ℤ) : ℝ)
      ≤ ((((Nset x (hh t)).card * (Tset t).card : ℤ) * bw (hh t) w ^ (M t) : ℤ) : ℝ) := by
    push_cast; push_cast at key; exact key
  exact_mod_cast this

end Erdos452
