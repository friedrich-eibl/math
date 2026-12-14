import Erdos452.F16
/-! # Large active sets -/
open Real Finset
namespace Erdos452

open Classical

lemma disjoint_below_above (t : ℕ) (ht : 1 ≤ t) (j : ℕ) {A B : Finset ℕ} (hA : A ⊆ Pall t)
    (hAj : Below t j A) (hBj : Above t j B) : Disjoint A B := by
  rw [Finset.disjoint_left]
  intro p hpA hpB
  obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 (hA hpA)
  have h1 := hAj p hpA i hi
  have h2 := hBj p hpB i hi
  omega

lemma Phc_union_le (t : ℕ) (x : ℝ) (w : ℕ → ℤ) (hb : 0 < bw (hh t) w) (hw : ∀ i, 0 ≤ w i)
    {A B : Finset ℕ} (hAB : Disjoint A B) :
    Phc t x w (A ∪ B) ≤ ∑ xa ∈ Conf A, (∏ p ∈ A, cn t w p (xa p)) *
      ∑ y ∈ Conf B, SN t x (theta A xa + theta B y) := by
  unfold Phc
  refine (conf_union_le hAB (cn t w) (cn_nonneg t w hb) (SN t x) (SN_nonneg t x)).trans ?_
  apply Finset.sum_le_sum; intro xa _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum; intro y _
  have h1 : ∏ p ∈ B, cn t w p (y p) ≤ 1 :=
    Finset.prod_le_one₀ (fun p _ => cn_nonneg t w hb p _) (fun p _ => cn_le_one t w hb hw p _)
  have h0 : 0 ≤ ∏ p ∈ A, cn t w p (xa p) := Finset.prod_nonneg fun p _ => cn_nonneg t w hb p _
  have h2 := SN_nonneg t x (theta A xa + theta B y)
  calc (∏ p ∈ A, cn t w p (xa p)) * (∏ p ∈ B, cn t w p (y p)) * SN t x (theta A xa + theta B y)
      ≤ (∏ p ∈ A, cn t w p (xa p)) * 1 * SN t x (theta A xa + theta B y) := by gcongr
    _ = _ := by ring

lemma large_j (t : ℕ) (ht : 1 ≤ t) (x : ℝ) (hx : 0 ≤ x) (w : ℕ → ℤ) (hb : 0 < bw (hh t) w)
    (hw : ∀ i, 0 ≤ w i)
    (Ym : ℕ) (hYm : ∀ p ∈ Pall t, p ≤ Ym) (hYm1 : 1 ≤ Ym) (hP : 1 ≤ (Pall t).card)
    (hN : 0 < (Nset x (hh t)).card)
    (hcount : (2 * m t + 1) * (Pall t).card ^ (2 * m t) * Ym ^ (2 * m t) * Ym ^ (4 * m t)
      ≤ (Nset x (hh t)).card)
    (Φ : ℕ → ℝ) (hΦ : ∀ i : Fin (J t), ∀ p ∈ Pset t i, Lp t w p ≤ Φ i)
    (hsup : ∀ i < J t, m t * 2 ^ bexp t i ≤ (Pset t i).card) (j : ℕ) :
    ∑ A ∈ (Pall t).powerset.filter (Below t j), ∑ B ∈ Bset t j,
        (kap t (A ∪ B) : ℝ) * Phc t x w (A ∪ B)
      ≤ 2 * ((Nset x (hh t)).card : ℝ) / (2 : ℝ) ^ (bexp t j * m t) *
        ((Tset t).card * ∏ i ∈ (univ : Finset (Fin (J t))).filter (fun i : Fin (J t) => (i : ℕ) < j),
            (1 + Φ (i : ℕ)) ^ (m t)) := by
  have hD : (0:ℝ) < (2 : ℝ) ^ (bexp t j * m t) := by positivity
  set N : ℝ := ((Nset x (hh t)).card : ℝ) with hNdef
  have step : ∀ A ∈ (Pall t).powerset.filter (Below t j),
      ∑ B ∈ Bset t j, (kap t (A ∪ B) : ℝ) * Phc t x w (A ∪ B)
        ≤ 2 * N / (2 : ℝ) ^ (bexp t j * m t) * ((kap t A : ℝ) * ∏ p ∈ A, Lp t w p) := by
    intro A hA
    simp only [Finset.mem_filter, Finset.mem_powerset] at hA
    have hkB : ∀ B ∈ Bset t j, (kap t (A ∪ B) : ℝ) ≤ (kap t A : ℝ) / (2 : ℝ) ^ (bexp t j * m t) := by
      intro B hB
      simp only [Bset, Finset.mem_filter, Finset.mem_powerset] at hB
      have h1 := kap_split t ht hsup j hA.1 hB.1 hA.2 hB.2.1
      have h2 : kap t (A ∪ B) * 2 ^ (bexp t j * m t) ≤ kap t A :=
        le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num)
          (Nat.mul_le_mul_left _ hB.2.2.1))) h1
      rw [le_div_iff₀ hD]; exact_mod_cast h2
    calc ∑ B ∈ Bset t j, (kap t (A ∪ B) : ℝ) * Phc t x w (A ∪ B)
        ≤ ∑ B ∈ Bset t j, (kap t A : ℝ) / (2 : ℝ) ^ (bexp t j * m t) *
            ∑ xa ∈ Conf A, (∏ p ∈ A, cn t w p (xa p)) * ∑ y ∈ Conf B, SN t x (theta A xa + theta B y) := by
          apply Finset.sum_le_sum; intro B hB
          have hBB := hB
          simp only [Bset, Finset.mem_filter, Finset.mem_powerset] at hBB
          have hAB := disjoint_below_above t ht j hA.1 hA.2 hBB.2.1
          apply mul_le_mul (hkB B hB) (Phc_union_le t x w hb hw hAB) (Phc_nonneg t x w hb _)
          positivity
      _ = (kap t A : ℝ) / (2 : ℝ) ^ (bexp t j * m t) *
            ∑ xa ∈ Conf A, (∏ p ∈ A, cn t w p (xa p)) *
              ∑ B ∈ Bset t j, ∑ y ∈ Conf B, SN t x (theta A xa + theta B y) := by
          rw [← Finset.mul_sum]; congr 1
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro xa _
          rw [Finset.mul_sum]
      _ ≤ (kap t A : ℝ) / (2 : ℝ) ^ (bexp t j * m t) *
            ∑ xa ∈ Conf A, (∏ p ∈ A, cn t w p (xa p)) * (2 * N) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Finset.sum_le_sum; intro xa _
          apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun p _ => cn_nonneg t w hb p _)
          exact bracket_bound t x hx j Ym hYm hYm1 hP hN hcount _
      _ = 2 * N / (2 : ℝ) ^ (bexp t j * m t) * ((kap t A : ℝ) * ∏ p ∈ A, Lp t w p) := by
          rw [← Finset.sum_mul]
          unfold Lp
          rw [sum_Conf_prod]
          ring
  calc _ ≤ ∑ A ∈ (Pall t).powerset.filter (Below t j),
        2 * N / (2 : ℝ) ^ (bexp t j * m t) * ((kap t A : ℝ) * ∏ p ∈ A, Lp t w p) := Finset.sum_le_sum step
    _ = 2 * N / (2 : ℝ) ^ (bexp t j * m t) * ∑ A ∈ (Pall t).powerset.filter (Below t j),
        (kap t A : ℝ) * ∏ p ∈ A, Lp t w p := by rw [Finset.mul_sum]
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mass_bound t ht j (Lp t w) (Lp_nonneg t w hb) Φ hΦ

/-- All large active sets are covered by the cut decomposition. -/
lemma large_cover (t : ℕ) (ht : 1 ≤ t) (x : ℝ) (w : ℕ → ℤ) (hb : 0 < bw (hh t) w) (hm : 1 ≤ m t) :
    ∑ S ∈ ((Pall t).powerset.filter (fun S => S.Nonempty)).filter (fun S => ¬ S.card < m t),
        (kap t S : ℝ) * Phc t x w S
      ≤ ∑ j ∈ range (J t), ∑ A ∈ (Pall t).powerset.filter (Below t j), ∑ B ∈ Bset t j,
          (kap t (A ∪ B) : ℝ) * Phc t x w (A ∪ B) := by
  set L := ((Pall t).powerset.filter (fun S => S.Nonempty)).filter (fun S => ¬ S.card < m t)
  set Dom := (range (J t)).sigma (fun j => (Pall t).powerset.filter (Below t j) ×ˢ Bset t j)
  have hnn : ∀ S, 0 ≤ (kap t S : ℝ) * Phc t x w S := fun S =>
    mul_nonneg (Nat.cast_nonneg _) (Phc_nonneg t x w hb S)
  rw [← Finset.sum_filter_of_ne (p := fun S => 0 < kap t S) (by
    intro S _ hne
    by_contra h; push Not at h
    have : kap t S = 0 := by omega
    rw [this] at hne; simp at hne)]
  calc _ ≤ ∑ S ∈ Dom.image (fun z => z.2.1 ∪ z.2.2), (kap t S : ℝ) * Phc t x w S := by
        apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun S _ _ => hnn S)
        intro S hS
        simp only [L, Finset.mem_filter, Finset.mem_powerset, not_lt] at hS
        obtain ⟨j, hj, A, B, hA, hAj, hB, hBj, hB1, hB2, -, rfl⟩ :=
          large_decomp t ht hS.1.1.1 hS.2 hm hS.1.2
        rw [Finset.mem_image]
        refine ⟨⟨j, (A, B)⟩, ?_, rfl⟩
        simp only [Dom, Finset.mem_sigma, Finset.mem_range, Finset.mem_product, Finset.mem_filter,
          Finset.mem_powerset, Bset]
        exact ⟨hj, ⟨hA, hAj⟩, hB, hBj, hB1, hB2⟩
    _ ≤ ∑ z ∈ Dom, (kap t (z.2.1 ∪ z.2.2) : ℝ) * Phc t x w (z.2.1 ∪ z.2.2) :=
        Finset.sum_image_le_of_nonneg (fun S _ => hnn S)
    _ = _ := by
        rw [Finset.sum_sigma]
        apply Finset.sum_congr rfl; intro j _
        rw [Finset.sum_product]

end Erdos452
