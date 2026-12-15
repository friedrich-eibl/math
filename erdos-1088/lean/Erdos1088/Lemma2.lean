import Erdos1088.Lemma1

/-!
# Lemma 2: crossing gaps between possible values

The potential of the paper is replaced by a discrete Riemann sum over a fine grid, so that
no integration is needed.
-/

open Finset

namespace Erdos1088

noncomputable section

/-! ### nearest breakpoints -/

/-- largest breakpoint `≤ t` -/
def lo (E : Finset ℝ) (t : ℝ) : ℝ :=
  if h : (E.filter (· ≤ t)).Nonempty then (E.filter (· ≤ t)).max' h else t

/-- smallest breakpoint `≥ t` -/
def hi (E : Finset ℝ) (t : ℝ) : ℝ :=
  if h : (E.filter (t ≤ ·)).Nonempty then (E.filter (t ≤ ·)).min' h else t

section breakpoints

variable {E : Finset ℝ} (h0 : (0:ℝ) ∈ E) (h2 : (2:ℝ) ∈ E)
include h0 h2

lemma lo_spec {t : ℝ} (ht0 : 0 ≤ t) :
    lo E t ∈ E ∧ lo E t ≤ t ∧ (∀ e ∈ E, e ≤ t → e ≤ lo E t) ∧ 0 ≤ lo E t := by
  have hne : (E.filter (· ≤ t)).Nonempty := ⟨0, Finset.mem_filter.2 ⟨h0, ht0⟩⟩
  simp only [lo, dif_pos hne]
  have hm := Finset.max'_mem _ hne
  rw [Finset.mem_filter] at hm
  refine ⟨hm.1, hm.2, fun e he het => Finset.le_max' _ _ (Finset.mem_filter.2 ⟨he, het⟩), ?_⟩
  exact Finset.le_max' _ _ (Finset.mem_filter.2 ⟨h0, ht0⟩)

lemma hi_spec {t : ℝ} (ht2 : t ≤ 2) :
    hi E t ∈ E ∧ t ≤ hi E t ∧ (∀ e ∈ E, t ≤ e → hi E t ≤ e) ∧ hi E t ≤ 2 := by
  have hne : (E.filter (t ≤ ·)).Nonempty := ⟨2, Finset.mem_filter.2 ⟨h2, ht2⟩⟩
  simp only [hi, dif_pos hne]
  have hm := Finset.min'_mem _ hne
  rw [Finset.mem_filter] at hm
  refine ⟨hm.1, hm.2, fun e he het => Finset.min'_le _ _ (Finset.mem_filter.2 ⟨he, het⟩), ?_⟩
  exact Finset.min'_le _ _ (Finset.mem_filter.2 ⟨h2, ht2⟩)

lemma no_between {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t ≤ 2) (x : ℝ) (hx : x ∈ E) :
    ¬ (lo E t < x ∧ x < hi E t) := by
  rintro ⟨h1, h3⟩
  rcases le_total x t with h | h
  · have := (lo_spec h0 h2 ht0).2.2.1 x hx h; linarith
  · have := (hi_spec h0 h2 ht2).2.2.1 x hx h; linarith

end breakpoints

/-- `(t - a)(b - t)` for the nearest breakpoints `a ≤ t ≤ b` -/
def hg (E : Finset ℝ) (t : ℝ) : ℝ := (t - lo E t) * (hi E t - t)

section hgap

variable {E : Finset ℝ} (h0 : (0:ℝ) ∈ E) (h2 : (2:ℝ) ∈ E)
include h0 h2

lemma hg_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t ≤ 2) :
    0 ≤ hg E t ∧ hg E t ≤ 2 * (t - lo E t) ∧ hg E t ≤ 2 * (hi E t - t) := by
  obtain ⟨-, hl1, -, hl0⟩ := lo_spec h0 h2 ht0
  obtain ⟨-, hh1, -, hh2⟩ := hi_spec h0 h2 ht2
  unfold hg
  refine ⟨mul_nonneg (by linarith) (by linarith), ?_, ?_⟩
  · nlinarith
  · nlinarith

lemma hg_lip {u t : ℝ} (hu0 : 0 ≤ u) (hut : u ≤ t) (ht2 : t ≤ 2) :
    |hg E t - hg E u| ≤ 2 * (t - u) := by
  have hu2 : u ≤ 2 := by linarith
  have ht0 : 0 ≤ t := by linarith
  obtain ⟨hgu0, hgu1, hgu2⟩ := hg_bounds h0 h2 hu0 hu2
  obtain ⟨hgt0, hgt1, hgt2⟩ := hg_bounds h0 h2 ht0 ht2
  obtain ⟨hlu, hlu1, hlu2, hlu0⟩ := lo_spec h0 h2 hu0
  obtain ⟨hlt, hlt1, hlt2, hlt0⟩ := lo_spec h0 h2 ht0
  obtain ⟨hhu, hhu1, hhu2, hhu0⟩ := hi_spec h0 h2 hu2
  obtain ⟨hht, hht1, hht2, hht0⟩ := hi_spec h0 h2 ht2
  rw [abs_sub_le_iff]
  by_cases hex : ∃ e ∈ E, u < e ∧ e ≤ t
  · obtain ⟨e, he, hue, het⟩ := hex
    have a1 := hhu2 e he hue.le
    have a2 := hlt2 e he het
    constructor <;> nlinarith
  push_neg at hex
  have hlo : lo E t = lo E u := by
    apply le_antisymm
    · apply hlu2 _ hlt
      by_contra h; push_neg at h
      have := hex _ hlt h; linarith
    · exact hlt2 _ hlu (hlu1.trans hut)
  by_cases huE : u ∈ E
  · have hhiu : hi E u = u := le_antisymm (hhu2 u huE le_rfl) hhu1
    have hlou : lo E u = u := le_antisymm hlu1 (hlu2 u huE le_rfl)
    have : hg E u = 0 := by unfold hg; rw [hhiu]; ring
    rw [this]
    have : hg E t = (t - u) * (hi E t - t) := by unfold hg; rw [hlo, hlou]
    rw [this]
    constructor <;> nlinarith
  · have hhi : hi E u = hi E t := by
      apply le_antisymm
      · exact hhu2 _ hht (hut.trans hht1)
      · apply hht2 _ hhu
        have hne : hi E u ≠ u := fun h => huE (h ▸ hhu)
        have : u < hi E u := lt_of_le_of_ne hhu1 (Ne.symm hne)
        exact (hex _ hhu this).le
    have e1 : hg E t - hg E u = (t - u) * (lo E u + hi E u - t - u) := by
      unfold hg; rw [hlo, ← hhi]; ring
    rw [e1]
    have hb1 : lo E u + hi E u - t - u ≤ 2 := by nlinarith
    have hb2 : -2 ≤ lo E u + hi E u - t - u := by
      have : t ≤ hi E u := hhi ▸ hht1
      nlinarith
    constructor <;> nlinarith

end hgap

/-- `√(ε² + h(t))` -/
def gg (E : Finset ℝ) (ε t : ℝ) : ℝ := Real.sqrt (ε ^ 2 + hg E t)

lemma sqrt_lip {ε x y : ℝ} (hε : 0 < ε) (hx : ε ^ 2 ≤ x) (hy : ε ^ 2 ≤ y) :
    |Real.sqrt x - Real.sqrt y| ≤ |x - y| / (2 * ε) := by
  have hx' : ε ≤ Real.sqrt x := Real.le_sqrt_of_sq_le hx
  have hy' : ε ≤ Real.sqrt y := Real.le_sqrt_of_sq_le hy
  have e : (Real.sqrt x - Real.sqrt y) * (Real.sqrt x + Real.sqrt y) = x - y := by
    have := Real.sq_sqrt (show 0 ≤ x by nlinarith)
    have := Real.sq_sqrt (show 0 ≤ y by nlinarith)
    nlinarith
  rw [le_div_iff₀ (by positivity), ← e, abs_mul]
  have : |Real.sqrt x + Real.sqrt y| = Real.sqrt x + Real.sqrt y := abs_of_pos (by linarith)
  rw [this]
  exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)

section ggsec

variable {E : Finset ℝ} (h0 : (0:ℝ) ∈ E) (h2 : (2:ℝ) ∈ E) {ε : ℝ} (hε : 0 < ε)
include h0 h2 hε

lemma gg_ge {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t ≤ 2) : ε ≤ gg E ε t := by
  unfold gg
  apply Real.le_sqrt_of_sq_le
  linarith [(hg_bounds h0 h2 ht0 ht2).1]

lemma gg_lip {u t : ℝ} (hu0 : 0 ≤ u) (hu2 : u ≤ 2) (ht0 : 0 ≤ t) (ht2 : t ≤ 2) :
    |gg E ε t - gg E ε u| ≤ |t - u| / ε := by
  unfold gg
  have hgu := (hg_bounds h0 h2 hu0 hu2).1
  have hgt := (hg_bounds h0 h2 ht0 ht2).1
  refine (sqrt_lip hε (by linarith) (by linarith)).trans ?_
  have : |ε ^ 2 + hg E t - (ε ^ 2 + hg E u)| ≤ 2 * |t - u| := by
    rw [show ε ^ 2 + hg E t - (ε ^ 2 + hg E u) = hg E t - hg E u by ring]
    rcases le_total u t with h | h
    · rw [abs_of_nonneg (by linarith : 0 ≤ t - u)]; exact hg_lip h0 h2 hu0 h ht2
    · rw [abs_sub_comm (hg E t), abs_sub_comm t u, abs_of_nonneg (by linarith : 0 ≤ u - t)]
      exact hg_lip h0 h2 ht0 h hu2
  rw [div_le_div_iff₀ (by positivity) hε]
  nlinarith [abs_nonneg (t - u)]

end ggsec

/-! ### the discrete potential -/

/-- `F(p) = ∑_{grid points t ≤ p} Δ / g(t)` -/
def Fp (E : Finset ℝ) (ε Δ p : ℝ) : ℝ :=
  ∑ k ∈ range (⌊2 / Δ⌋₊ + 1), if (k : ℝ) * Δ ≤ p then Δ / gg E ε (k * Δ) else 0

section Fsec

variable (E : Finset ℝ) (ε Δ : ℝ) (hΔ : 0 < Δ)

lemma gg_nonneg' (t : ℝ) : 0 ≤ gg E ε t := Real.sqrt_nonneg _

lemma Fp_nonneg (p : ℝ) (hΔ : 0 < Δ) : 0 ≤ Fp E ε Δ p :=
  Finset.sum_nonneg fun k _ => by
    split_ifs
    · exact div_nonneg hΔ.le (gg_nonneg' E ε _)
    · exact le_rfl

lemma Fp_mono {q p : ℝ} (hqp : q ≤ p) (hΔ : 0 < Δ) : Fp E ε Δ q ≤ Fp E ε Δ p :=
  Finset.sum_le_sum fun k _ => by
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (h1.trans hqp) h2
    · exact div_nonneg hΔ.le (gg_nonneg' E ε _)
    · exact le_rfl

include hΔ in
lemma Fp_sub {q p : ℝ} (hq : 0 ≤ q) (hqp : q ≤ p) (hp : p ≤ 2) :
    Fp E ε Δ p - Fp E ε Δ q =
      ∑ k ∈ Ioc ⌊q / Δ⌋₊ ⌊p / Δ⌋₊, Δ / gg E ε (k * Δ) := by
  unfold Fp
  rw [← Finset.sum_sub_distrib]
  have h1 : ∀ k ∈ range (⌊2 / Δ⌋₊ + 1),
      ((if (k : ℝ) * Δ ≤ p then Δ / gg E ε (k * Δ) else 0) -
        if (k : ℝ) * Δ ≤ q then Δ / gg E ε (k * Δ) else 0) =
      if (q < (k : ℝ) * Δ ∧ (k : ℝ) * Δ ≤ p) then Δ / gg E ε (k * Δ) else 0 := by
    intro k _
    by_cases ha : (k : ℝ) * Δ ≤ q
    · have : (k : ℝ) * Δ ≤ p := ha.trans hqp
      simp [ha, this, not_lt.2 ha]
    · push_neg at ha
      by_cases hb : (k : ℝ) * Δ ≤ p
      · simp [hb, ha, not_le.2 ha]
      · simp [hb, not_le.2 ha]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext k
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
  have hp0 : 0 ≤ p / Δ := div_nonneg (hq.trans hqp) hΔ.le
  have hq0 : 0 ≤ q / Δ := div_nonneg hq hΔ.le
  constructor
  · rintro ⟨_, h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [Nat.floor_lt hq0, div_lt_iff₀ hΔ]; exact h1
    · rw [Nat.le_floor_iff hp0, le_div_iff₀ hΔ]; exact h2
  · rintro ⟨h1, h2⟩
    rw [Nat.floor_lt hq0, div_lt_iff₀ hΔ] at h1
    rw [Nat.le_floor_iff hp0, le_div_iff₀ hΔ] at h2
    refine ⟨?_, h1, h2⟩
    have : k ≤ ⌊2 / Δ⌋₊ := by
      rw [Nat.le_floor_iff (by positivity), le_div_iff₀ hΔ]; linarith
    omega

include hΔ in
lemma card_Ioc_bounds {q p : ℝ} (hq : 0 ≤ q) (hqp : q ≤ p) :
    (p - q) / Δ - 1 ≤ ((Ioc ⌊q / Δ⌋₊ ⌊p / Δ⌋₊).card : ℝ) ∧
    ((Ioc ⌊q / Δ⌋₊ ⌊p / Δ⌋₊).card : ℝ) ≤ (p - q) / Δ + 1 := by
  have hp0 : 0 ≤ p / Δ := div_nonneg (hq.trans hqp) hΔ.le
  have hq0 : 0 ≤ q / Δ := div_nonneg hq hΔ.le
  have hmono : ⌊q / Δ⌋₊ ≤ ⌊p / Δ⌋₊ := Nat.floor_le_floor (div_le_div_of_nonneg_right hqp hΔ.le)
  rw [Nat.card_Ioc, Nat.cast_sub hmono]
  have a1 := Nat.floor_le hp0
  have a2 := Nat.lt_floor_add_one (p / Δ)
  have a3 := Nat.floor_le hq0
  have a4 := Nat.lt_floor_add_one (q / Δ)
  have : (p - q) / Δ = p / Δ - q / Δ := sub_div _ _ _
  constructor <;> linarith

include hΔ in
lemma Fp_lower {q p G : ℝ} (hq : 0 ≤ q) (hqp : q ≤ p) (hp : p ≤ 2) (hG : 0 < G)
    (hg : ∀ t, q < t → t ≤ p → gg E ε t ≤ G) (hgpos : ∀ t, q < t → t ≤ p → 0 < gg E ε t) :
    ((p - q) / Δ - 1) * (Δ / G) ≤ Fp E ε Δ p - Fp E ε Δ q := by
  rw [Fp_sub E ε Δ hΔ hq hqp hp]
  have hc := (card_Ioc_bounds Δ hΔ hq hqp).1
  calc ((p - q) / Δ - 1) * (Δ / G) ≤ ((Ioc ⌊q / Δ⌋₊ ⌊p / Δ⌋₊).card : ℝ) * (Δ / G) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
    _ = ∑ _k ∈ Ioc ⌊q / Δ⌋₊ ⌊p / Δ⌋₊, Δ / G := by simp
    _ ≤ _ := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [Finset.mem_Ioc] at hk
        have hq0 : 0 ≤ q / Δ := div_nonneg hq hΔ.le
        have hp0 : 0 ≤ p / Δ := div_nonneg (hq.trans hqp) hΔ.le
        have h1 := (Nat.floor_lt hq0).1 hk.1
        have h2 := (Nat.le_floor_iff hp0).1 hk.2
        rw [div_lt_iff₀ hΔ] at h1
        rw [le_div_iff₀ hΔ] at h2
        exact div_le_div_of_nonneg_left hΔ.le (hgpos _ h1 h2) (hg _ h1 h2)

include hΔ in
lemma Fp_upper {q p G : ℝ} (hq : 0 ≤ q) (hqp : q ≤ p) (hp : p ≤ 2) (hG : 0 < G)
    (hg : ∀ t, q < t → t ≤ p → G ≤ gg E ε t) :
    Fp E ε Δ p - Fp E ε Δ q ≤ ((p - q) / Δ + 1) * (Δ / G) := by
  rw [Fp_sub E ε Δ hΔ hq hqp hp]
  have hc := (card_Ioc_bounds Δ hΔ hq hqp).2
  calc ∑ k ∈ Ioc ⌊q / Δ⌋₊ ⌊p / Δ⌋₊, Δ / gg E ε (k * Δ)
      ≤ ∑ _k ∈ Ioc ⌊q / Δ⌋₊ ⌊p / Δ⌋₊, Δ / G := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [Finset.mem_Ioc] at hk
        have hq0 : 0 ≤ q / Δ := div_nonneg hq hΔ.le
        have hp0 : 0 ≤ p / Δ := div_nonneg (hq.trans hqp) hΔ.le
        have h1 := (Nat.floor_lt hq0).1 hk.1
        have h2 := (Nat.le_floor_iff hp0).1 hk.2
        rw [div_lt_iff₀ hΔ] at h1
        rw [le_div_iff₀ hΔ] at h2
        exact div_le_div_of_nonneg_left hΔ.le hG (hg _ h1 h2)
    _ = ((Ioc ⌊q / Δ⌋₊ ⌊p / Δ⌋₊).card : ℝ) * (Δ / G) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)

end Fsec

end

end Erdos1088
