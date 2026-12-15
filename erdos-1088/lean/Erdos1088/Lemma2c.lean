import Erdos1088.Lemma2b

/-!
# Lemma 2, conclusion: the halving iteration
-/

open Finset

namespace Erdos1088

noncomputable section

/-- the constant `c` of Lemma 2 -/
@[irreducible] def c0 : ℝ := 1 / 2 ^ 134

lemma c0_pos : 0 < c0 := by unfold c0; positivity

/-- an entry value `z` does not sit inside a long gap between breakpoints -/
def Gap (E : Finset ℝ) (ε z : ℝ) : Prop :=
  ∀ e ∈ E, ∀ e' ∈ E, e < z → z < e' → (e' - e ≤ ε ∨ ∃ x ∈ E, e < x ∧ x < e')

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

lemma mean_mem (A : α → β → ℝ) (I : Finset α) (J : Finset β) (hI : I.Nonempty)
    (hJ : J.Nonempty) (h : ∀ i ∈ I, ∀ j ∈ J, 0 ≤ A i j ∧ A i j ≤ 2) :
    0 ≤ mean A I J ∧ mean A I J ≤ 2 := by
  have hN : (0:ℝ) < (I.card : ℝ) * J.card := by
    have := Finset.card_pos.2 hI; have := Finset.card_pos.2 hJ; positivity
  unfold mean
  constructor
  · apply div_nonneg _ hN.le
    exact Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj => (h i hi j hj).1
  · rw [div_le_iff₀ hN]
    unfold bsum
    calc ∑ i ∈ I, ∑ j ∈ J, A i j ≤ ∑ i ∈ I, ∑ j ∈ J, (2:ℝ) :=
          Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => (h i hi j hj).2
      _ = 2 * ((I.card : ℝ) * J.card) := by simp; ring

lemma var_le_one (A : α → β → ℝ) (I : Finset α) (J : Finset β) (hI : I.Nonempty)
    (hJ : J.Nonempty) (h : ∀ i ∈ I, ∀ j ∈ J, 0 ≤ A i j ∧ A i j ≤ 2) : var A I J ≤ 1 := by
  have hN : (0:ℝ) < (I.card : ℝ) * J.card := by
    have := Finset.card_pos.2 hI; have := Finset.card_pos.2 hJ; positivity
  refine (var_le_msq A I J 1).trans ?_
  rw [div_le_one hN]
  unfold bsum
  calc ∑ i ∈ I, ∑ j ∈ J, (A i j - 1) ^ 2 ≤ ∑ i ∈ I, ∑ j ∈ J, (1:ℝ) :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => by
          have := h i hi j hj; nlinarith
    _ = (I.card : ℝ) * J.card := by simp

lemma var_nonneg (A : α → β → ℝ) (I : Finset α) (J : Finset β) : 0 ≤ var A I J := by
  unfold var
  apply div_nonneg _ (by positivity)
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- the variance controls `h` at the mean -/
lemma hg_le_var {E : Finset ℝ} (h0 : (0:ℝ) ∈ E) (h2 : (2:ℝ) ∈ E) {ε : ℝ}
    (A : α → β → ℝ) (I : Finset α) (J : Finset β) (hI : I.Nonempty) (hJ : J.Nonempty)
    (hr : ∀ i ∈ I, ∀ j ∈ J, 0 ≤ A i j ∧ A i j ≤ 2) (hgap : ∀ i ∈ I, ∀ j ∈ J, Gap E ε (A i j))
    (hv : ε ^ 2 < var A I J) : hg E (mean A I J) ≤ var A I J := by
  obtain ⟨hp0, hp2⟩ := mean_mem A I J hI hJ hr
  set p := mean A I J
  obtain ⟨hl, hl1, -, hl0⟩ := lo_spec h0 h2 hp0
  obtain ⟨hh, hh1, -, hh2⟩ := hi_spec h0 h2 hp2
  set a := lo E p
  set b := hi E p
  by_cases hshort : b - a ≤ ε
  · unfold hg
    have : (p - a) * (b - p) ≤ (b - a) ^ 2 / 4 := by nlinarith [sq_nonneg (p - a - (b - p))]
    have : (b - a) ^ 2 ≤ ε ^ 2 := by
      have : 0 ≤ b - a := by linarith
      nlinarith
    nlinarith
  push_neg at hshort
  have hout : ∀ i ∈ I, ∀ j ∈ J, 0 ≤ (A i j - a) * (A i j - b) := by
    intro i hi j hj
    by_contra hneg
    push_neg at hneg
    have h1 : a < A i j ∧ A i j < b := by
      rcases lt_or_ge (A i j) a with h | h
      · nlinarith
      rcases le_or_gt b (A i j) with h' | h'
      · nlinarith
      exact ⟨lt_of_le_of_ne h (fun hh => by rw [← hh] at hneg; simp at hneg), h'⟩
    rcases hgap i hi j hj a hl b hh h1.1 h1.2 with h | ⟨x, hx, hx1, hx2⟩
    · linarith
    · exact no_between h0 h2 hp0 hp2 x hx ⟨hx1, hx2⟩
  have hN : (0:ℝ) < (I.card : ℝ) * J.card := by
    have := Finset.card_pos.2 hI; have := Finset.card_pos.2 hJ; positivity
  have hsum0 : bsum (fun i j => A i j - p) I J = 0 := by
    rw [bsum_sub_const, bsum_mean A I J hI hJ]; ring
  have key : bsum (fun i j => (A i j - a) * (A i j - b)) I J =
      bsum (fun i j => (A i j - p) ^ 2) I J + (2 * p - a - b) * bsum (fun i j => A i j - p) I J
        - ((I.card : ℝ) * J.card) * ((p - a) * (b - p)) := by
    unfold bsum
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    rw [Finset.card_eq_sum_ones I, Nat.cast_sum, Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.card_eq_sum_ones J, Nat.cast_sum, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast; ring
  have hnn : 0 ≤ bsum (fun i j => (A i j - a) * (A i j - b)) I J :=
    Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj => hout i hi j hj
  rw [key, hsum0, mul_zero, add_zero] at hnn
  have hvar : var A I J * ((I.card : ℝ) * J.card) = bsum (fun i j => (A i j - p) ^ 2) I J := by
    unfold var; field_simp; rfl
  unfold hg
  nlinarith

section iteration

variable (E : Finset ℝ) (h0 : (0:ℝ) ∈ E) (h2 : (2:ℝ) ∈ E) (hE : ∀ e ∈ E, 0 ≤ e)
  (A : α → β → ℝ) (R0 : ℕ) (hA : RankLE A R0) (I0 : Finset α) (J0 : Finset β)
  (hr : ∀ i ∈ I0, ∀ j ∈ J0, 0 ≤ A i j ∧ A i j ≤ 2)
  (hgap : ∀ i ∈ I0, ∀ j ∈ J0, Gap E (1 / (8 * Real.sqrt (R0 + 1))) (A i j))

/-- the parameters of Lemma 2 -/
def sR (R0 : ℕ) : ℝ := Real.sqrt (R0 + 1)
def epsR (R0 : ℕ) : ℝ := 1 / (8 * sR R0)
def DeltaR (R0 : ℕ) : ℝ := c0 * epsR R0 / (2 * sR R0)

lemma sR_ge (R0 : ℕ) : 1 ≤ sR R0 := by
  unfold sR; rw [Real.le_sqrt (by norm_num) (by positivity)]; simp

lemma epsR_pos (R0 : ℕ) : 0 < epsR R0 := by
  unfold epsR; have := sR_ge R0; positivity

lemma DeltaR_pos (R0 : ℕ) : 0 < DeltaR R0 := by
  unfold DeltaR; have := sR_ge R0; have := epsR_pos R0; have := c0_pos; positivity

lemma DeltaR_le (R0 : ℕ) : DeltaR R0 ≤ epsR R0 := by
  unfold DeltaR
  have h1 := sR_ge R0; have h2 := epsR_pos R0
  rw [div_le_iff₀ (by positivity)]
  have : c0 ≤ 1 := by unfold c0; rw [div_le_one (by positivity)]; norm_num
  nlinarith

/-- the potential -/
def Phi (A : α → β → ℝ) (R0 : ℕ) (I : Finset α) (J : Finset β) : ℝ :=
  sR R0 * Fp E (epsR R0) (DeltaR R0) (mean A I J) +
    (c0 / 16) * Real.logb 2 (var A I J / epsR R0 ^ 2)

lemma Phi_nonneg (I : Finset α) (J : Finset β) (hv : epsR R0 ^ 2 < var A I J) :
    0 ≤ Phi E A R0 I J := by
  unfold Phi
  have := Fp_nonneg E (epsR R0) (DeltaR R0) (mean A I J) (DeltaR_pos R0)
  have := sR_ge R0
  have : 0 < Real.logb 2 (var A I J / epsR R0 ^ 2) := by
    apply Real.logb_pos (by norm_num)
    rw [lt_div_iff₀ (by have := epsR_pos R0; positivity)]; linarith
  have := c0_pos
  positivity

set_option maxHeartbeats 1600000 in
include h0 h2 hE hA hr hgap in
/-- one step of the iteration -/
lemma step (I : Finset α) (J : Finset β) (hI : I ⊆ I0) (hJ : J ⊆ J0) (x y : ℕ) (hx : 1 ≤ x)
    (hy : 1 ≤ y) (hIc : I.card = 2 ^ x) (hJc : J.card = 2 ^ y)
    (hv : epsR R0 ^ 2 < var A I J) :
    ∃ I' ⊆ I, ∃ J' ⊆ J, 2 * I'.card = I.card ∧ 2 * J'.card = J.card ∧
      (var A I' J' ≤ epsR R0 ^ 2 ∨ Phi E A R0 I' J' ≤ Phi E A R0 I J - c0 / 8) := by
  set s := sR R0
  set ε := epsR R0
  set Δ := DeltaR R0
  have hs1 : 1 ≤ s := sR_ge R0
  have hε : 0 < ε := epsR_pos R0
  have hΔ : 0 < Δ := DeltaR_pos R0
  have hc : 0 < c0 := c0_pos
  have hs0 : s ≠ 0 := by linarith
  have hsε : s * ε = 1 / 8 := by
    show s * (1 / (8 * s)) = 1 / 8
    rw [mul_one_div, div_eq_div_iff (mul_ne_zero (by norm_num) hs0) (by norm_num)]; ring
  have hεdef : 1 / (8 * Real.sqrt (R0 + 1)) = ε := rfl
  rw [hεdef] at hgap
  have hIa : I.card = 2 * 2 ^ (x - 1) := by rw [hIc, ← pow_succ']; congr 1; omega
  have hJb : J.card = 2 * 2 ^ (y - 1) := by rw [hJc, ← pow_succ']; congr 1; omega
  have ha1 : 1 ≤ 2 ^ (x - 1) := Nat.one_le_two_pow
  have hb1 : 1 ≤ 2 ^ (y - 1) := Nat.one_le_two_pow
  have hIne : I.Nonempty := Finset.card_pos.1 (by omega)
  have hJne : J.Nonempty := Finset.card_pos.1 (by omega)
  have hrIJ : ∀ i ∈ I, ∀ j ∈ J, 0 ≤ A i j ∧ A i j ≤ 2 := fun i hi j hj => hr i (hI hi) j (hJ hj)
  have hgIJ : ∀ i ∈ I, ∀ j ∈ J, Gap E ε (A i j) := fun i hi j hj => hgap i (hI hi) j (hJ hj)
  obtain ⟨hp0, hp2⟩ := mean_mem A I J hIne hJne hrIJ
  set p := mean A I J
  set v := var A I J
  have hhg : hg E p ≤ v := hg_le_var h0 h2 A I J hIne hJne hrIJ hgIJ hv
  have hgg_le : gg E ε p ≤ Real.sqrt (2 * v) := by
    unfold gg; apply Real.sqrt_le_sqrt; nlinarith
  have hgg_ge : ε ≤ gg E ε p := gg_ge h0 h2 hε hp0 hp2
  -- the half of minimum mean
  set Hs := (I.powersetCard (2 ^ (x - 1))) ×ˢ (J.powersetCard (2 ^ (y - 1)))
  have hHs : Hs.Nonempty := by
    obtain ⟨T, hT⟩ := Finset.powersetCard_nonempty.2 (show 2 ^ (x - 1) ≤ I.card by omega)
    obtain ⟨U, hU⟩ := Finset.powersetCard_nonempty.2 (show 2 ^ (y - 1) ≤ J.card by omega)
    exact ⟨(T, U), Finset.mem_product.2 ⟨hT, hU⟩⟩
  obtain ⟨H1, hH1, hmin⟩ := Hs.exists_min_image (fun H => mean A H.1 H.2) hHs
  rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hH1
  set δ := p - mean A H1.1 H1.2
  have hδ : ∀ I' ⊆ I, ∀ J' ⊆ J, 2 * I'.card = I.card → 2 * J'.card = J.card →
      p - δ ≤ mean A I' J' := by
    intro I' hI' J' hJ' h1 h2'
    have := hmin (I', J') (by
      rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
      exact ⟨⟨hI', by linarith⟩, ⟨hJ', by linarith⟩⟩)
    simp only [δ]; linarith
  obtain ⟨I1, hI1, J1, hJ1, hI1c, hJ1c, -, hvar1⟩ :=
    lemma1 A R0 hA I J (2 ^ (x - 1)) (2 ^ (y - 1)) ha1 hb1 hIa hJb
  set u := c0 * gg E ε p / s
  have hu0 : 0 ≤ u := div_nonneg (mul_nonneg hc.le (le_trans hε.le hgg_ge)) (by linarith)
  have hu2Δ : 2 * Δ ≤ u := by
    simp only [u, Δ, DeltaR, ε]
    rw [show 2 * (c0 * epsR R0 / (2 * sR R0)) = c0 * epsR R0 / sR R0 by field_simp]
    apply div_le_div_of_nonneg_right _ (by linarith)
    exact mul_le_mul_of_nonneg_left hgg_ge hc.le
  have hu8 : u / ε = 8 * c0 * gg E ε p := by
    simp only [u]; field_simp
    have : s * ε = 1 / 8 := hsε
    nlinarith
  by_cases hcase : u ≤ δ
  · -- descend through the half of minimum mean
    refine ⟨H1.1, hH1.1.1, H1.2, hH1.2.1, by omega, by omega, ?_⟩
    by_cases hv1 : var A H1.1 H1.2 ≤ ε ^ 2
    · left; exact hv1
    right
    push_neg at hv1
    obtain ⟨-, hvar4, -⟩ := half_bounds A I J (2 ^ (x - 1)) (2 ^ (y - 1)) ha1 hb1 hIa hJb δ
      (fun I' h1 J' h2 h3 h4 => by have := hδ I' h1 J' h2 h3 h4; linarith) H1.1 hH1.1.1 H1.2
      hH1.2.1 (by omega) (by omega)
    have hm1 : mean A H1.1 H1.2 = p - δ := by simp only [δ]; ring
    have hq0 : 0 ≤ p - δ := by
      rw [← hm1]
      exact (mean_mem A H1.1 H1.2 (half_nonempty _ ha1 hIa (by omega))
        (half_nonempty _ hb1 hJb (by omega))
        (fun i hi j hj => hrIJ i (hH1.1.1 hi) j (hH1.2.1 hj))).1
    have hF : Fp E ε Δ (p - δ) ≤ Fp E ε Δ p - c0 / (4 * s) := by
      have hmono := Fp_mono E ε Δ (show p - δ ≤ p - u by linarith) hΔ
      have hlow := Fp_lower E ε Δ hΔ (show 0 ≤ p - u by linarith) (show p - u ≤ p by
        linarith) hp2 (show 0 < 2 * gg E ε p by linarith)
        (fun t ht1 ht2 => by
          have ht0 : 0 ≤ t := by linarith
          have := gg_lip h0 h2 hε hp0 hp2 ht0 (by linarith)
          have habs : |t - p| ≤ u := by rw [abs_le]; constructor <;> linarith
          have : gg E ε t ≤ gg E ε p + u / ε := by
            have := (abs_le.1 this).2
            have : |t - p| / ε ≤ u / ε := div_le_div_of_nonneg_right habs hε.le
            linarith
          rw [hu8] at this
          have : 8 * c0 ≤ 1 := by unfold c0; rw [mul_one_div, div_le_one (by positivity)]; norm_num
          nlinarith)
        (fun t ht1 ht2 => lt_of_lt_of_le hε (gg_ge h0 h2 hε (by linarith) (by linarith)))
      have e1 : ((p - (p - u)) / Δ - 1) * (Δ / (2 * gg E ε p)) ≥ c0 / (4 * s) := by
        rw [show p - (p - u) = u by ring]
        have hgp : 0 < gg E ε p := lt_of_lt_of_le hε hgg_ge
        have : (u / Δ - 1) ≥ u / (2 * Δ) := by
          rw [ge_iff_le, div_le_iff₀ (by positivity)]
          have : u / Δ * (2 * Δ) = 2 * u := by field_simp
          nlinarith
        calc ((u / Δ - 1)) * (Δ / (2 * gg E ε p)) ≥ u / (2 * Δ) * (Δ / (2 * gg E ε p)) :=
              mul_le_mul_of_nonneg_right this (by positivity)
          _ = c0 / (4 * s) := by simp only [u]; field_simp; ring
      linarith
    unfold Phi
    rw [hm1]
    have hlog : Real.logb 2 (var A H1.1 H1.2 / ε ^ 2) ≤ 2 + Real.logb 2 (v / ε ^ 2) := by
      have hvpos : 0 < v / ε ^ 2 := by
        apply div_pos _ (by positivity); nlinarith [sq_nonneg ε]
      calc Real.logb 2 (var A H1.1 H1.2 / ε ^ 2) ≤ Real.logb 2 (4 * (v / ε ^ 2)) := by
            apply Real.logb_le_logb_of_le (by norm_num) (div_pos (by nlinarith) (by positivity))
            rw [mul_div_assoc']; exact div_le_div_of_nonneg_right hvar4 (by positivity)
        _ = 2 + Real.logb 2 (v / ε ^ 2) := by
            rw [Real.logb_mul (by norm_num) hvpos.ne']
            congr 1
            rw [show (4:ℝ) = 2 ^ (2:ℕ) by norm_num, Real.logb_pow, Real.logb_self_eq_one
              (by norm_num)]
            norm_num
    have : s * Fp E ε Δ (p - δ) ≤ s * Fp E ε Δ p - c0 / 4 := by
      have := mul_le_mul_of_nonneg_left hF (by linarith : 0 ≤ s)
      rw [mul_sub, show s * (c0 / (4 * s)) = c0 / 4 by field_simp] at this
      exact this
    have := mul_le_mul_of_nonneg_left hlog (by linarith : 0 ≤ c0 / 16)
    linarith
  · -- the half of Lemma 1
    push_neg at hcase
    refine ⟨I1, hI1, J1, hJ1, hI1c, hJ1c, ?_⟩
    have hδ0 := (half_bounds A I J (2 ^ (x - 1)) (2 ^ (y - 1)) ha1 hb1 hIa hJb δ
      (fun I' h1 J' h2 h3 h4 => by have := hδ I' h1 J' h2 h3 h4; linarith) I1 hI1 J1 hJ1 hI1c
      hJ1c)
    obtain ⟨hmean3, -, hδnn⟩ := hδ0
    have hvH : var A I1 J1 ≤ v / 2 ^ 120 := by
      have := hvar1 δ (fun I' h1 J' h2 h3 h4 => by have := hδ I' h1 J' h2 h3 h4; linarith)
      have hv0 : 0 ≤ v := var_nonneg A I J
      have hsq : Real.sqrt v * Real.sqrt (2 * v) ≤ 3 / 2 * v := by
        rw [← Real.sqrt_mul hv0, show v * (2 * v) = 2 * v ^ 2 by ring, Real.sqrt_mul (by norm_num),
          Real.sqrt_sq hv0]
        have : Real.sqrt 2 ≤ 3 / 2 := by
          rw [Real.sqrt_le_left (by norm_num)]; norm_num
        nlinarith
      calc var A I1 J1 ≤ 4096 * (2 * s * Real.sqrt v) * δ := this
        _ ≤ 4096 * (2 * s * Real.sqrt v) * u := by
            apply mul_le_mul_of_nonneg_left hcase.le (by positivity)
        _ = 8192 * c0 * (Real.sqrt v * gg E ε p) := by simp only [u]; field_simp; ring
        _ ≤ 8192 * c0 * (Real.sqrt v * Real.sqrt (2 * v)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul_of_nonneg_left hgg_le (Real.sqrt_nonneg _)
        _ ≤ 8192 * c0 * (3 / 2 * v) := mul_le_mul_of_nonneg_left hsq (by positivity)
        _ ≤ v / 2 ^ 120 := by
            unfold c0; rw [mul_one_div]
            have : (8192 : ℝ) / 2 ^ 134 * (3 / 2 * v) = v * (12288 / 2 ^ 134) := by ring
            rw [this, div_eq_mul_one_div v]
            apply mul_le_mul_of_nonneg_left _ hv0
            norm_num
    by_cases hv1 : var A I1 J1 ≤ ε ^ 2
    · left; exact hv1
    right
    push_neg at hv1
    have hlog : Real.logb 2 (var A I1 J1 / ε ^ 2) ≤ Real.logb 2 (v / ε ^ 2) - 120 := by
      have hvpos : 0 < v / ε ^ 2 := by
        apply div_pos _ (by positivity); nlinarith [sq_nonneg ε]
      calc Real.logb 2 (var A I1 J1 / ε ^ 2) ≤ Real.logb 2 ((v / ε ^ 2) / 2 ^ 120) := by
            apply Real.logb_le_logb_of_le (by norm_num) (div_pos (by nlinarith) (by positivity))
            rw [div_div, mul_comm, ← div_div]
            exact div_le_div_of_nonneg_right hvH (by positivity)
        _ = Real.logb 2 (v / ε ^ 2) - 120 := by
            rw [Real.logb_div hvpos.ne' (by positivity), Real.logb_pow, Real.logb_self_eq_one
              (by norm_num)]
            norm_num
    have hm0 : 0 ≤ mean A I1 J1 ∧ mean A I1 J1 ≤ 2 :=
      mean_mem A I1 J1 (half_nonempty _ ha1 hIa hI1c) (half_nonempty _ hb1 hJb hJ1c)
        (fun i hi j hj => hrIJ i (hI1 hi) j (hJ1 hj))
    have hF : Fp E ε Δ (mean A I1 J1) ≤ Fp E ε Δ p + 7 * c0 / s := by
      rcases le_total (mean A I1 J1) p with hle | hle
      · have := Fp_mono E ε Δ hle hΔ
        have : 0 ≤ 7 * c0 / s := div_nonneg (by linarith) (by linarith)
        linarith
      have hup := Fp_upper E ε Δ hΔ hp0 hle hm0.2 (show 0 < gg E ε p / 2 by
          have := lt_of_lt_of_le hε hgg_ge; linarith)
        (fun t ht1 ht2 => by
          have ht0 : 0 ≤ t := by linarith
          have ht2' : t ≤ 2 := by linarith [hm0.2]
          have := gg_lip h0 h2 hε hp0 hp2 ht0 ht2'
          have habs : |t - p| ≤ 3 * u := by
            rw [abs_le]; constructor <;> nlinarith
          have : gg E ε p - 3 * (u / ε) ≤ gg E ε t := by
            have := (abs_le.1 this).1
            have : |t - p| / ε ≤ 3 * u / ε := div_le_div_of_nonneg_right habs hε.le
            rw [mul_div_assoc] at this
            linarith
          rw [hu8] at this
          have : 24 * c0 ≤ 1 / 2 := by
            unfold c0; rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; norm_num
          have := lt_of_lt_of_le hε hgg_ge
          nlinarith)
      have hgp : 0 < gg E ε p := lt_of_lt_of_le hε hgg_ge
      have : ((mean A I1 J1 - p) / Δ + 1) * (Δ / (gg E ε p / 2)) ≤ 7 * c0 / s := by
        have h3 : mean A I1 J1 - p ≤ 3 * u := by linarith
        calc ((mean A I1 J1 - p) / Δ + 1) * (Δ / (gg E ε p / 2))
            = (mean A I1 J1 - p + Δ) * (2 / gg E ε p) := by field_simp
          _ ≤ (3 * u + u / 2) * (2 / gg E ε p) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity); linarith
          _ = 7 * c0 / s := by simp only [u]; field_simp; ring
      linarith
    unfold Phi
    have : s * Fp E ε Δ (mean A I1 J1) ≤ s * Fp E ε Δ p + 7 * c0 := by
      have := mul_le_mul_of_nonneg_left hF (by linarith : 0 ≤ s)
      rw [mul_add, show s * (7 * c0 / s) = 7 * c0 by field_simp] at this
      exact this
    have := mul_le_mul_of_nonneg_left hlog (by linarith : 0 ≤ c0 / 16)
    linarith

include h0 h2 hE hA hr hgap in
/-- the iteration, by induction on the potential budget -/
lemma iterate (Nst : ℕ) : ∀ (I : Finset α) (J : Finset β) (x y : ℕ), I ⊆ I0 → J ⊆ J0 →
    I.card = 2 ^ x → J.card = 2 ^ y →
    (epsR R0 ^ 2 < var A I J → Phi E A R0 I J ≤ Nst * (c0 / 8)) →
    ∃ I' ⊆ I, ∃ J' ⊆ J, ∃ t : ℕ, t ≤ Nst + 1 ∧ t ≤ x ∧ t ≤ y ∧ I'.card = 2 ^ (x - t) ∧
      J'.card = 2 ^ (y - t) ∧ (x = t ∨ y = t ∨ var A I' J' ≤ epsR R0 ^ 2) := by
  induction Nst with
  | zero =>
    intro I J x y hI hJ hIc hJc hΦ
    by_cases hterm : x = 0 ∨ y = 0 ∨ var A I J ≤ epsR R0 ^ 2
    · refine ⟨I, le_rfl, J, le_rfl, 0, by omega, by omega, by omega, by simp [hIc], by simp [hJc], ?_⟩
      rcases hterm with h | h | h
      · left; omega
      · right; left; omega
      · right; right; exact h
    push_neg at hterm
    obtain ⟨hx, hy, hv⟩ := hterm
    obtain ⟨I', hI', J', hJ', hI'c, hJ'c, hres⟩ :=
      step E h0 h2 hE A R0 hA I0 J0 hr hgap I J hI hJ x y (by omega) (by omega) hIc hJc hv
    refine ⟨I', hI', J', hJ', 1, by omega, by omega, by omega, ?_, ?_, ?_⟩
    · have : 2 * I'.card = 2 * 2 ^ (x - 1) := by rw [hI'c, hIc, ← pow_succ']; congr 1; omega
      omega
    · have : 2 * J'.card = 2 * 2 ^ (y - 1) := by rw [hJ'c, hJc, ← pow_succ']; congr 1; omega
      omega
    right; right
    rcases hres with h | h
    · exact h
    · by_contra hv'
      push_neg at hv'
      have := Phi_nonneg E A R0 I' J' hv'
      have := hΦ hv
      have := c0_pos
      simp at *
      linarith
  | succ m ih =>
    intro I J x y hI hJ hIc hJc hΦ
    by_cases hterm : x = 0 ∨ y = 0 ∨ var A I J ≤ epsR R0 ^ 2
    · refine ⟨I, le_rfl, J, le_rfl, 0, by omega, by omega, by omega, by simp [hIc], by simp [hJc], ?_⟩
      rcases hterm with h | h | h
      · left; omega
      · right; left; omega
      · right; right; exact h
    push_neg at hterm
    obtain ⟨hx, hy, hv⟩ := hterm
    obtain ⟨I', hI', J', hJ', hI'c, hJ'c, hres⟩ :=
      step E h0 h2 hE A R0 hA I0 J0 hr hgap I J hI hJ x y (by omega) (by omega) hIc hJc hv
    have hI'c' : I'.card = 2 ^ (x - 1) := by
      have : 2 * I'.card = 2 * 2 ^ (x - 1) := by rw [hI'c, hIc, ← pow_succ']; congr 1; omega
      omega
    have hJ'c' : J'.card = 2 ^ (y - 1) := by
      have : 2 * J'.card = 2 * 2 ^ (y - 1) := by rw [hJ'c, hJc, ← pow_succ']; congr 1; omega
      omega
    rcases hres with h | h
    · refine ⟨I', hI', J', hJ', 1, by omega, by omega, by omega, hI'c', hJ'c', Or.inr (Or.inr h)⟩
    · obtain ⟨I'', hI'', J'', hJ'', t, ht, htx, hty, h1, h2', h3⟩ :=
        ih I' J' (x - 1) (y - 1) (hI'.trans hI) (hJ'.trans hJ) hI'c' hJ'c' (fun hv' => by
          have := hΦ hv; push_cast at this; linarith)
      refine ⟨I'', hI''.trans hI', J'', hJ''.trans hJ', t + 1, by omega, by omega, by omega,
        ?_, ?_, ?_⟩
      · rw [h1]; congr 1; omega
      · rw [h2']; congr 1; omega
      · rcases h3 with h | h | h
        · left; omega
        · right; left; omega
        · right; right; exact h

end iteration

end

end Erdos1088
