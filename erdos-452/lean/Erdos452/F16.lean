import Erdos452.F15
import Erdos452.F8
/-! # Small active sets, and the spacing bound for the upper group -/
open Real Finset
namespace Erdos452

open Classical

noncomputable def Lp (t : ℕ) (w : ℕ → ℤ) (p : ℕ) : ℝ := ∑ a ∈ Ico 1 p, cn t w p a

lemma prime_of_Pall {t p : ℕ} (hp : p ∈ Pall t) : p.Prime := by
  obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hp
  exact (Finset.mem_filter.1 hi).2

lemma Conf_support {B B' : Finset ℕ} {y : ℕ → ℕ} (h : y ∈ Conf B) (h' : y ∈ Conf B') : B = B' := by
  ext p
  constructor
  · intro hp
    by_contra hp'
    have h1 := (Finset.mem_Ico.1 ((mem_Conf.1 h).1 p hp)).1
    rw [(mem_Conf.1 h').2 p hp'] at h1; omega
  · intro hp
    by_contra hp'
    have h1 := (Finset.mem_Ico.1 ((mem_Conf.1 h').1 p hp)).1
    rw [(mem_Conf.1 h).2 p hp'] at h1; omega

/-- `SN(u) ≤ q/2` when `u` has denominator `q`. -/
lemma SN_le_of_dZ (t : ℕ) (x : ℝ) (hx : 0 ≤ x) (u : ℝ) (q : ℝ) (hq : 0 < q) (hu : 1 / q ≤ dZ u) :
    SN t x u ≤ q := by
  have hpos : 0 < dZ u := lt_of_lt_of_le (by positivity) hu
  refine (SN_le_dZ x hx (hh t) u hpos).trans ?_
  rw [div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ hq] at hu
  nlinarith

lemma Phc_le_prod (t : ℕ) (x : ℝ) (w : ℕ → ℤ) (S : Finset ℕ) (K : ℝ) (hb : 0 < bw (hh t) w)
    (hK : ∀ a ∈ Conf S, SN t x (theta S a) ≤ K) :
    Phc t x w S ≤ K * ∏ p ∈ S, Lp t w p := by
  unfold Phc Lp
  rw [← sum_Conf_prod, Finset.mul_sum]
  apply Finset.sum_le_sum; intro a ha
  rw [mul_comm K]
  exact mul_le_mul_of_nonneg_left (hK a ha) (Finset.prod_nonneg fun p _ => cn_nonneg t w hb p _)

lemma Lp_nonneg (t : ℕ) (w : ℕ → ℤ) (hb : 0 < bw (hh t) w) (p : ℕ) : 0 ≤ Lp t w p :=
  Finset.sum_nonneg fun a _ => cn_nonneg t w hb p a

/-- Small active sets (`1 ≤ |S| < m`). -/
lemma small_bound (t : ℕ) (ht : 1 ≤ t) (x : ℝ) (hx : 0 ≤ x) (w : ℕ → ℤ) (hb : 0 < bw (hh t) w)
    (Ym : ℕ) (hYm : ∀ p ∈ Pall t, p ≤ Ym) (hYm1 : 1 ≤ Ym)
    (Φ : ℕ → ℝ) (hΦ : ∀ i : Fin (J t), ∀ p ∈ Pset t i, Lp t w p ≤ Φ i) :
    ∑ S ∈ ((Pall t).powerset.filter (fun S => S.Nonempty)).filter (fun S => S.card < m t),
        (kap t S : ℝ) * Phc t x w S
      ≤ (Ym : ℝ) ^ (m t) * ((Tset t).card *
          ∏ i ∈ (univ : Finset (Fin (J t))).filter (fun i : Fin (J t) => (i : ℕ) < J t),
            (1 + Φ (i : ℕ)) ^ (m t)) := by
  have hYR : (1 : ℝ) ≤ Ym := by exact_mod_cast hYm1
  calc _ ≤ ∑ S ∈ ((Pall t).powerset.filter (fun S => S.Nonempty)).filter (fun S => S.card < m t),
          (kap t S : ℝ) * ((Ym : ℝ) ^ (m t) * ∏ p ∈ S, Lp t w p) := by
        apply Finset.sum_le_sum; intro S hS
        simp only [Finset.mem_filter, Finset.mem_powerset] at hS
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        apply Phc_le_prod t x w S _ hb
        intro a ha
        have hpr : ∀ p ∈ S, p.Prime := fun p hp => prime_of_Pall (hS.1.1 hp)
        have hq := dZ_conf_ge hpr hS.1.2 ha
        have hqpos : (0:ℝ) < ((∏ p ∈ S, p : ℕ) : ℝ) := by
          exact_mod_cast Finset.prod_pos fun p hp => (hpr p hp).pos
        refine (SN_le_of_dZ t x hx _ _ hqpos hq).trans ?_
        have h1 : ∏ p ∈ S, p ≤ Ym ^ S.card := prod_le_pow_card S Ym (fun p hp => hYm p (hS.1.1 hp))
        have h2 : Ym ^ S.card ≤ Ym ^ (m t) := Nat.pow_le_pow_right hYm1 hS.2.le
        exact_mod_cast h1.trans h2
    _ = (Ym : ℝ) ^ (m t) * ∑ S ∈ ((Pall t).powerset.filter (fun S => S.Nonempty)).filter
          (fun S => S.card < m t), (kap t S : ℝ) * ∏ p ∈ S, Lp t w p := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro S _; ring
    _ ≤ (Ym : ℝ) ^ (m t) * ∑ S ∈ (Pall t).powerset.filter (Below t (J t)),
          (kap t S : ℝ) * ∏ p ∈ S, Lp t w p := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro S hS
          simp only [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
          exact ⟨hS.1.1, fun p _ i _ => i.2⟩
        · intro S _ _
          exact mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun p _ => Lp_nonneg t w hb p)
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mass_bound t ht (J t) (Lp t w) (Lp_nonneg t w hb) Φ hΦ

/-- Upper sets for cut index `j`. -/
noncomputable def Bset (t j : ℕ) : Finset (Finset ℕ) :=
  (Pall t).powerset.filter (fun B => Above t j B ∧ m t ≤ B.card ∧ B.card ≤ 2 * m t)

lemma card_Bsigma (t j : ℕ) (Ym : ℕ) (hYm : ∀ p ∈ Pall t, p ≤ Ym) (hYm1 : 1 ≤ Ym)
    (hP : 1 ≤ (Pall t).card) :
    ((Bset t j).sigma (fun B => Conf B)).card
      ≤ (2 * m t + 1) * (Pall t).card ^ (2 * m t) * Ym ^ (2 * m t) := by
  rw [Finset.card_sigma]
  calc ∑ B ∈ Bset t j, (Conf B).card ≤ ∑ B ∈ Bset t j, Ym ^ (2 * m t) := by
        apply Finset.sum_le_sum; intro B hB
        simp only [Bset, Finset.mem_filter, Finset.mem_powerset] at hB
        refine (card_Conf_le B).trans ((prod_le_pow_card B Ym fun p hp => hYm p (hB.1 hp)).trans ?_)
        exact Nat.pow_le_pow_right hYm1 hB.2.2.2
    _ = (Bset t j).card * Ym ^ (2 * m t) := by simp
    _ ≤ _ := by
        apply Nat.mul_le_mul_right
        refine le_trans (Finset.card_le_card ?_) (card_small_subsets (Pall t) (2 * m t) hP)
        intro B hB
        simp only [Bset, Finset.mem_filter] at hB ⊢
        exact ⟨hB.1, hB.2.2.2⟩

set_option maxHeartbeats 2000000 in
/-- The spacing bound for the upper group: for any shift `v`,
`∑_{B,y} SN(v + θ_y) ≤ 2 |N|`. -/
lemma bracket_bound (t : ℕ) (x : ℝ) (hx : 0 ≤ x) (j : ℕ) (Ym : ℕ)
    (hYm : ∀ p ∈ Pall t, p ≤ Ym) (hYm1 : 1 ≤ Ym) (hP : 1 ≤ (Pall t).card)
    (hN : 0 < (Nset x (hh t)).card)
    (hcount : (2 * m t + 1) * (Pall t).card ^ (2 * m t) * Ym ^ (2 * m t) * Ym ^ (4 * m t)
      ≤ (Nset x (hh t)).card) (v : ℝ) :
    ∑ B ∈ Bset t j, ∑ y ∈ Conf B, SN t x (v + theta B y) ≤ 2 * ((Nset x (hh t)).card : ℝ) := by
  have hNpos : (0:ℝ) < ((Nset x (hh t)).card : ℝ) := by exact_mod_cast hN
  have hQ2 : (0:ℝ) < (Ym : ℝ) ^ (4 * m t) := by positivity
  have key := spacing ((Bset t j).sigma (fun B => Conf B)) (fun i => theta i.1 i.2)
    (1 / (2 * (Ym : ℝ) ^ (4 * m t)))
    (by
      rintro ⟨B, y⟩ hi ⟨B', y'⟩ hk hne
      have hi' := Finset.mem_sigma.1 hi
      have hk' := Finset.mem_sigma.1 hk
      have hiB := Finset.mem_filter.1 hi'.1
      have hkB := Finset.mem_filter.1 hk'.1
      have hBP : B ⊆ Pall t := Finset.mem_powerset.1 hiB.1
      have hBP' : B' ⊆ Pall t := Finset.mem_powerset.1 hkB.1
      have hyy : y ≠ y' := by
        intro h; subst h
        have := Conf_support hi'.2 hk'.2; subst this; exact hne rfl
      have hpr : ∀ p ∈ B ∪ B', p.Prime := fun p hp => prime_of_Pall
        ((Finset.union_subset hBP hBP') hp)
      have h1 := dZ_conf_sep hpr hi'.2 hk'.2 hyy
      have h2 : ∏ p ∈ B ∪ B', p ≤ Ym ^ (4 * m t) := by
        refine (prod_le_pow_card _ Ym fun p hp => hYm p ((Finset.union_subset hBP hBP') hp)).trans ?_
        apply Nat.pow_le_pow_right hYm1
        have c1 : B.card ≤ 2 * m t := hiB.2.2.2
        have c2 : B'.card ≤ 2 * m t := hkB.2.2.2
        have := Finset.card_union_le B B'; omega
      have hpos : (0:ℝ) < ((∏ p ∈ B ∪ B', p : ℕ) : ℝ) := by
        exact_mod_cast Finset.prod_pos fun p hp => (hpr p hp).pos
      have h2' : ((∏ p ∈ B ∪ B', p : ℕ) : ℝ) ≤ (Ym : ℝ) ^ (4 * m t) := by exact_mod_cast h2
      calc 2 * (1 / (2 * (Ym : ℝ) ^ (4 * m t))) = 1 / (Ym : ℝ) ^ (4 * m t) := by field_simp
        _ ≤ 1 / ((∏ p ∈ B ∪ B', p : ℕ) : ℝ) := one_div_le_one_div_of_le hpos h2'
        _ ≤ _ := h1)
    v (fun i => SN t x (v + theta i.1 i.2) / ((Nset x (hh t)).card : ℝ))
    ((Ym : ℝ) ^ (4 * m t) / ((Nset x (hh t)).card : ℝ))
    (by intro i _; rw [div_le_one hNpos]; exact SN_le_card _ _)
    (by
      intro i _ hi
      apply div_le_div_of_nonneg_right _ hNpos.le
      have hpos : 0 < dZ (v + theta i.1 i.2) := lt_of_lt_of_le (by positivity) hi
      refine (SN_le_dZ x hx (hh t) _ hpos).trans ?_
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ (by positivity)] at hi
      nlinarith)
    (by positivity)
  have hcard := card_Bsigma t j Ym hYm hYm1 hP
  have hI : (((Bset t j).sigma (fun B => Conf B)).card : ℝ) * (Ym : ℝ) ^ (4 * m t)
      ≤ ((Nset x (hh t)).card : ℝ) := by
    have : ((Bset t j).sigma (fun B => Conf B)).card * Ym ^ (4 * m t) ≤ (Nset x (hh t)).card :=
      le_trans (Nat.mul_le_mul_right _ hcard) hcount
    exact_mod_cast this
  rw [← Finset.sum_div, div_le_iff₀ hNpos] at key
  rw [Finset.sum_sigma']
  generalize (∑ i ∈ (Bset t j).sigma (fun B => Conf B), SN t x (v + theta i.1 i.2)) = Z at key ⊢
  generalize (((Bset t j).sigma (fun B => Conf B)).card : ℝ) = Ic at key hI
  generalize ((Nset x (hh t)).card : ℝ) = N at key hI hNpos ⊢
  generalize (Ym : ℝ) ^ (4 * m t) = Q at key hI
  have e : (1 + Ic * (Q / N)) * N = N + Ic * Q := by field_simp
  rw [e] at key
  linarith

end Erdos452
