import Erdos452.F14
/-! # Reduction of the coefficient sum to active configurations -/
open Real Finset
namespace Erdos452

open Classical

noncomputable def cn (t : ℕ) (w : ℕ → ℤ) (p a : ℕ) : ℝ := ‖cw (hh t) w p a‖ / (bw (hh t) w : ℝ)
noncomputable def SN (t : ℕ) (x : ℝ) (u : ℝ) : ℝ := ‖∑ n ∈ Nset x (hh t), e (n * u)‖
noncomputable def Phc (t : ℕ) (x : ℝ) (w : ℕ → ℤ) (S : Finset ℕ) : ℝ :=
  ∑ a ∈ Conf S, (∏ p ∈ S, cn t w p (a p)) * SN t x (theta S a)

lemma cn_nonneg (t : ℕ) (w : ℕ → ℤ) (hb : 0 < bw (hh t) w) (p a : ℕ) : 0 ≤ cn t w p a :=
  div_nonneg (norm_nonneg _) (by exact_mod_cast hb.le)

lemma cn_le_one (t : ℕ) (w : ℕ → ℤ) (hb : 0 < bw (hh t) w) (hw : ∀ i, 0 ≤ w i) (p a : ℕ) :
    cn t w p a ≤ 1 := by
  unfold cn
  rw [div_le_one (by exact_mod_cast hb)]
  exact norm_cw_le _ _ hw p a

lemma SN_nonneg (t : ℕ) (x u : ℝ) : 0 ≤ SN t x u := norm_nonneg _

lemma Phc_nonneg (t : ℕ) (x : ℝ) (w : ℕ → ℤ) (hb : 0 < bw (hh t) w) (S : Finset ℕ) :
    0 ≤ Phc t x w S :=
  Finset.sum_nonneg fun a _ => mul_nonneg (Finset.prod_nonneg fun p _ => cn_nonneg t w hb p _)
    (SN_nonneg _ _ _)

lemma coeff_to_conf (t : ℕ) (ht : 1 ≤ t) (x : ℝ) (w : ℕ → ℤ) (hb : 0 < bw (hh t) w) :
    ((∑ u ∈ Icc 1 (M t), |(Dpoly t x w).coeff u| : ℤ) : ℝ)
      ≤ (bw (hh t) w : ℝ) ^ (M t) *
        ∑ S ∈ (Pall t).powerset.filter (fun S => S.Nonempty), (kap t S : ℝ) * Phc t x w S := by
  have h1 := sum_abs_coeff_le t ht x w hb.le
  have h1' : ((∑ u ∈ Icc 1 (M t), |(Dpoly t x w).coeff u| : ℤ) : ℝ)
      ≤ ∑ T ∈ Tset t, ∑ S ∈ (Tunion t T).powerset.filter (fun S => S.Nonempty),
          (bw (hh t) w : ℝ) ^ (M t - S.card) * |((∑ n ∈ Nset x (hh t), G (hh t) w S n : ℤ) : ℝ)| := by
    have := (Int.cast_le (R := ℝ)).2 h1
    push_cast at this ⊢
    exact this
  refine h1'.trans ?_
  have hdc := double_count t (fun S => S.Nonempty) (fun S => (bw (hh t) w : ℝ) ^ (M t) * Phc t x w S)
  have hr : (bw (hh t) w : ℝ) ^ (M t) *
        ∑ S ∈ (Pall t).powerset.filter (fun S => S.Nonempty), (kap t S : ℝ) * Phc t x w S
      = ∑ S ∈ (Pall t).powerset.filter (fun S => S.Nonempty),
          (kap t S : ℝ) * ((bw (hh t) w : ℝ) ^ (M t) * Phc t x w S) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro S _; ring
  rw [hr, ← hdc]
  · apply Finset.sum_le_sum; intro T hT
    apply Finset.sum_le_sum; intro S hS
    simp only [Finset.mem_filter, Finset.mem_powerset] at hS
    have hpos : ∀ p ∈ S, 0 < p := fun p hp => (prime_of_Tunion hT (hS.1 hp)).pos
    have hcard : S.card ≤ M t := by
      rw [← card_Tunion ht hT]; exact Finset.card_le_card hS.1
    have hbR : (0:ℝ) < bw (hh t) w := by exact_mod_cast hb
    refine (mul_le_mul_of_nonneg_left (norm_sum_G_le (hh t) w S hpos _) (pow_nonneg hbR.le _)).trans
      (le_of_eq ?_)
    unfold Phc
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _
    have : ∏ p ∈ S, ‖cw (hh t) w p (a p)‖ = (bw (hh t) w : ℝ) ^ S.card * ∏ p ∈ S, cn t w p (a p) := by
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; intro p _
      unfold cn; field_simp
    rw [this, ← mul_assoc, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hcard, SN]; ring

end Erdos452
