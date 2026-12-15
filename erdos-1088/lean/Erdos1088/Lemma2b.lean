import Erdos1088.Lemma2

/-!
# Lemma 2, continued: the total size of the discrete potential

Over one segment between consecutive breakpoints the grid sum telescopes, so the whole
potential is `O(|E|²)`.
-/

open Finset

namespace Erdos1088

noncomputable section

lemma tele_up (f φ : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b)
    (h : ∀ k, a < k → k ≤ b → f k ≤ φ k - φ (k - 1)) :
    ∑ k ∈ Ioc a b, f k ≤ φ b - φ a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ioc_succ_top hab]
    have h1 := ih (fun k hk1 hk2 => h k hk1 (by omega))
    have h2 := h (b + 1) (by omega) le_rfl
    simp only [Nat.add_sub_cancel] at h2
    linarith

lemma tele_down (f φ : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b)
    (h : ∀ k, a ≤ k → k < b → f k ≤ φ k - φ (k + 1)) :
    ∑ k ∈ Ico a b, f k ≤ φ a - φ b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab]
    have h1 := ih (fun k hk1 hk2 => h k hk1 (by omega))
    have h2 := h b hab (by omega)
    linarith

/-- one telescoping step for `1/√y` -/
lemma inv_sqrt_tele {Δ w y ε : ℝ} (hΔ : 0 < Δ) (hw : 0 < w) (hε : 0 < ε)
    (hy : ε ^ 2 ≤ y - Δ * w) :
    Δ / Real.sqrt y ≤ (2 / w) * (Real.sqrt y - Real.sqrt (y - Δ * w)) := by
  set A := Real.sqrt y
  set Bq := Real.sqrt (y - Δ * w)
  have hy0 : 0 ≤ y - Δ * w := le_trans (sq_nonneg ε) hy
  have hA2 : A ^ 2 = y := Real.sq_sqrt (by nlinarith)
  have hB2 : Bq ^ 2 = y - Δ * w := Real.sq_sqrt hy0
  have hB0 : 0 ≤ Bq := Real.sqrt_nonneg _
  have hApos : 0 < A := Real.sqrt_pos.2 (by nlinarith)
  rw [div_le_iff₀ hApos]
  have key : Δ * w = A ^ 2 - Bq ^ 2 := by rw [hA2, hB2]; ring
  have e : 2 / w * (A - Bq) * A = (2 * (A - Bq) * A) / w := by field_simp
  rw [e, le_div_iff₀ hw]
  nlinarith [sq_nonneg (A - Bq)]

lemma sqrt_two_sq_le {ε w : ℝ} (hε : 0 ≤ ε) (hw : 0 ≤ w) :
    Real.sqrt (ε ^ 2 + 2 * w * w) ≤ ε + 2 * w := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith

section seg

variable (ε Δ : ℝ) (hε : 0 < ε) (hΔ : 0 < Δ) (e e' : ℝ) (he : 0 ≤ e) (hee : e < e')
include hε hΔ he hee

/-- grid indices strictly inside `(e, e')` -/
def Kset (N : ℕ) : Finset ℕ := (range (N + 1)).filter (fun k => e < (k : ℝ) * Δ ∧ (k : ℝ) * Δ < e')

lemma Kset_sub (N : ℕ) (k : ℕ) (hk : k ∈ Kset Δ e e' N) :
    ⌊e / Δ⌋₊ + 1 ≤ k ∧ (k : ℝ) * Δ < e' ∧ e < (k : ℝ) * Δ := by
  unfold Kset at hk
  rw [Finset.mem_filter] at hk
  refine ⟨?_, hk.2.2, hk.2.1⟩
  have : ⌊e / Δ⌋₊ < k := by
    rw [Nat.floor_lt (div_nonneg he hΔ.le), div_lt_iff₀ hΔ]; exact hk.2.1
  omega

lemma seg_up (N : ℕ) :
    ∑ k ∈ Kset Δ e e' N, Δ / Real.sqrt (ε ^ 2 + ((k : ℝ) * Δ - e) * ((e' - e) / 2)) ≤
      Δ / ε + 4 := by
  set w := (e' - e) / 2 with hw
  have hwpos : 0 < w := by rw [hw]; linarith
  set f : ℕ → ℝ := fun k => Δ / Real.sqrt (ε ^ 2 + ((k : ℝ) * Δ - e) * w)
  have fnn : ∀ k, 0 ≤ f k := fun k => div_nonneg hΔ.le (Real.sqrt_nonneg _)
  set k0 := ⌊e / Δ⌋₊ + 1
  set k1 := ⌊e' / Δ⌋₊
  have hk0e : e < (k0 : ℝ) * Δ := by
    have := Nat.lt_floor_add_one (e / Δ)
    rw [div_lt_iff₀ hΔ] at this
    simp only [k0]; push_cast; linarith
  by_cases hK : k0 ≤ k1
  swap
  · have : Kset Δ e e' N = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro k hk
      obtain ⟨h1, h2, -⟩ := Kset_sub ε Δ hε hΔ e e' he hee N k hk
      have : k ≤ k1 := by
        rw [Nat.le_floor_iff (div_nonneg (by linarith) hΔ.le), le_div_iff₀ hΔ]; linarith
      omega
    rw [this]; simp; positivity
  have hsub : Kset Δ e e' N ⊆ insert k0 (Ioc k0 k1) := by
    intro k hk
    obtain ⟨h1, h2, -⟩ := Kset_sub ε Δ hε hΔ e e' he hee N k hk
    have : k ≤ k1 := by
      rw [Nat.le_floor_iff (div_nonneg (by linarith) hΔ.le), le_div_iff₀ hΔ]; linarith
    rw [Finset.mem_insert, Finset.mem_Ioc]; omega
  calc ∑ k ∈ Kset Δ e e' N, f k ≤ ∑ k ∈ insert k0 (Ioc k0 k1), f k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => fnn k)
    _ = f k0 + ∑ k ∈ Ioc k0 k1, f k := by
        rw [Finset.sum_insert (by simp)]
    _ ≤ Δ / ε + 4 := by
        have hf0 : f k0 ≤ Δ / ε := by
          apply div_le_div_of_nonneg_left hΔ.le hε
          apply Real.le_sqrt_of_sq_le
          nlinarith
        set φ : ℕ → ℝ := fun k => (2 / w) * Real.sqrt (ε ^ 2 + ((k : ℝ) * Δ - e) * w)
        have htel := tele_up f φ k0 k1 hK (fun k hk1 hk2 => by
          have hk1' : (1 : ℕ) ≤ k := by omega
          have hcast : (((k - 1 : ℕ) : ℝ)) = (k : ℝ) - 1 := by
            rw [Nat.cast_sub hk1']; simp
          simp only [f, φ, hcast]
          have hkm : e < ((k : ℝ) - 1) * Δ := by
            have : (k0 : ℝ) ≤ (k : ℝ) - 1 := by
              have : k0 ≤ k - 1 := by omega
              exact_mod_cast (show ((k0 : ℕ) : ℝ) ≤ ((k - 1 : ℕ) : ℝ) by exact_mod_cast this) |>.trans
                (le_of_eq hcast)
            nlinarith
          have := inv_sqrt_tele (y := ε ^ 2 + ((k : ℝ) * Δ - e) * w) hΔ hwpos hε (by nlinarith)
          have e1 : ε ^ 2 + ((k : ℝ) * Δ - e) * w - Δ * w = ε ^ 2 + (((k : ℝ) - 1) * Δ - e) * w := by
            ring
          rw [e1] at this
          linarith)
        have hφ1 : φ k1 ≤ (2 / w) * (ε + 2 * w) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          refine le_trans (Real.sqrt_le_sqrt ?_) (sqrt_two_sq_le hε.le hwpos.le)
          have : (k1 : ℝ) * Δ ≤ e' := by
            have := Nat.floor_le (div_nonneg (by linarith : 0 ≤ e') hΔ.le)
            rw [le_div_iff₀ hΔ] at this; exact this
          have : (k1 : ℝ) * Δ - e ≤ 2 * w := by rw [hw]; linarith
          nlinarith
        have hφ0 : (2 / w) * ε ≤ φ k0 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Real.le_sqrt_of_sq_le
          nlinarith
        have : (2 / w) * (ε + 2 * w) - (2 / w) * ε = 4 := by field_simp; ring
        linarith

lemma seg_down (N : ℕ) :
    ∑ k ∈ Kset Δ e e' N, Δ / Real.sqrt (ε ^ 2 + (e' - (k : ℝ) * Δ) * ((e' - e) / 2)) ≤
      Δ / ε + 4 := by
  set w := (e' - e) / 2 with hw
  have hwpos : 0 < w := by rw [hw]; linarith
  set f : ℕ → ℝ := fun k => Δ / Real.sqrt (ε ^ 2 + (e' - (k : ℝ) * Δ) * w)
  have fnn : ∀ k, 0 ≤ f k := fun k => div_nonneg hΔ.le (Real.sqrt_nonneg _)
  set k0 := ⌊e / Δ⌋₊ + 1
  set km := ⌈e' / Δ⌉₊ - 1
  have hk0e : e < (k0 : ℝ) * Δ := by
    have := Nat.lt_floor_add_one (e / Δ)
    rw [div_lt_iff₀ hΔ] at this
    simp only [k0]; push_cast; linarith
  have hx : 0 < e' / Δ := div_pos (by linarith) hΔ
  have hceil1 : 1 ≤ ⌈e' / Δ⌉₊ := Nat.one_le_iff_ne_zero.2 (by
    intro h; rw [Nat.ceil_eq_zero] at h; linarith)
  have hkm : (km : ℝ) * Δ < e' := by
    have h1 := Nat.ceil_lt_add_one hx.le
    have : (km : ℝ) = (⌈e' / Δ⌉₊ : ℝ) - 1 := by
      simp only [km]; rw [Nat.cast_sub hceil1]; simp
    rw [this]
    have : ((⌈e' / Δ⌉₊ : ℝ) - 1) < e' / Δ := by linarith
    rw [lt_div_iff₀ hΔ] at this; exact this
  have hmem : ∀ k ∈ Kset Δ e e' N, k0 ≤ k ∧ k ≤ km := by
    intro k hk
    obtain ⟨h1, h2, -⟩ := Kset_sub ε Δ hε hΔ e e' he hee N k hk
    refine ⟨h1, ?_⟩
    have : k < ⌈e' / Δ⌉₊ := by
      rw [Nat.lt_ceil, lt_div_iff₀ hΔ]; exact h2
    omega
  by_cases hK : k0 ≤ km
  swap
  · have : Kset Δ e e' N = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro k hk; have := hmem k hk; omega
    rw [this]; simp; positivity
  have hsub : Kset Δ e e' N ⊆ insert km (Ico k0 km) := by
    intro k hk
    have := hmem k hk
    rw [Finset.mem_insert, Finset.mem_Ico]; omega
  calc ∑ k ∈ Kset Δ e e' N, f k ≤ ∑ k ∈ insert km (Ico k0 km), f k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => fnn k)
    _ = f km + ∑ k ∈ Ico k0 km, f k := by rw [Finset.sum_insert (by simp)]
    _ ≤ Δ / ε + 4 := by
        have hf0 : f km ≤ Δ / ε := by
          apply div_le_div_of_nonneg_left hΔ.le hε
          apply Real.le_sqrt_of_sq_le
          nlinarith
        set φ : ℕ → ℝ := fun k => (2 / w) * Real.sqrt (ε ^ 2 + (e' - (k : ℝ) * Δ) * w)
        have htel := tele_down f φ k0 km hK (fun k hk1 hk2 => by
          simp only [f, φ]
          have hk1Δ : ((k + 1 : ℕ) : ℝ) * Δ < e' := by
            have : ((k + 1 : ℕ) : ℝ) ≤ km := by exact_mod_cast hk2
            nlinarith
          push_cast at hk1Δ ⊢
          have := inv_sqrt_tele (y := ε ^ 2 + (e' - (k : ℝ) * Δ) * w) hΔ hwpos hε (by nlinarith)
          have e1 : ε ^ 2 + (e' - (k : ℝ) * Δ) * w - Δ * w =
              ε ^ 2 + (e' - ((k : ℝ) + 1) * Δ) * w := by ring
          rw [e1] at this
          linarith)
        have hφ1 : φ k0 ≤ (2 / w) * (ε + 2 * w) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          refine le_trans (Real.sqrt_le_sqrt ?_) (sqrt_two_sq_le hε.le hwpos.le)
          have : e' - (k0 : ℝ) * Δ ≤ 2 * w := by rw [hw]; linarith
          nlinarith
        have hφ0 : (2 / w) * ε ≤ φ km := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Real.le_sqrt_of_sq_le
          nlinarith
        have : (2 / w) * (ε + 2 * w) - (2 / w) * ε = 4 := by field_simp; ring
        linarith

lemma seg_bound (N : ℕ) :
    ∑ k ∈ Kset Δ e e' N, Δ / Real.sqrt (ε ^ 2 + ((k : ℝ) * Δ - e) * (e' - (k : ℝ) * Δ)) ≤
      2 * (Δ / ε) + 8 := by
  have h1 := seg_up ε Δ hε hΔ e e' he hee N
  have h2 := seg_down ε Δ hε hΔ e e' he hee N
  have : ∑ k ∈ Kset Δ e e' N, Δ / Real.sqrt (ε ^ 2 + ((k : ℝ) * Δ - e) * (e' - (k : ℝ) * Δ)) ≤
      ∑ k ∈ Kset Δ e e' N, (Δ / Real.sqrt (ε ^ 2 + ((k : ℝ) * Δ - e) * ((e' - e) / 2)) +
        Δ / Real.sqrt (ε ^ 2 + (e' - (k : ℝ) * Δ) * ((e' - e) / 2))) := by
    refine Finset.sum_le_sum fun k hk => ?_
    obtain ⟨-, h2, h3⟩ := Kset_sub ε Δ hε hΔ e e' he hee N k hk
    set t := (k : ℝ) * Δ
    have a1 : 0 ≤ Δ / Real.sqrt (ε ^ 2 + (t - e) * ((e' - e) / 2)) :=
      div_nonneg hΔ.le (Real.sqrt_nonneg _)
    have a2 : 0 ≤ Δ / Real.sqrt (ε ^ 2 + (e' - t) * ((e' - e) / 2)) :=
      div_nonneg hΔ.le (Real.sqrt_nonneg _)
    rcases le_total t ((e + e') / 2) with h | h
    · have : Δ / Real.sqrt (ε ^ 2 + (t - e) * (e' - t)) ≤
          Δ / Real.sqrt (ε ^ 2 + (t - e) * ((e' - e) / 2)) := by
        apply div_le_div_of_nonneg_left hΔ.le
        · apply Real.sqrt_pos.2; nlinarith
        · apply Real.sqrt_le_sqrt; nlinarith
      linarith
    · have : Δ / Real.sqrt (ε ^ 2 + (t - e) * (e' - t)) ≤
          Δ / Real.sqrt (ε ^ 2 + (e' - t) * ((e' - e) / 2)) := by
        apply div_le_div_of_nonneg_left hΔ.le
        · apply Real.sqrt_pos.2; nlinarith
        · apply Real.sqrt_le_sqrt; nlinarith
      linarith
  rw [Finset.sum_add_distrib] at this
  linarith

end seg

/-- the set of segments between consecutive breakpoints -/
def Seg (E : Finset ℝ) : Finset (ℝ × ℝ) :=
  (E ×ˢ E).filter (fun s => s.1 < s.2 ∧ ∀ x ∈ E, ¬ (s.1 < x ∧ x < s.2))

lemma Fp_two {E : Finset ℝ} (h0 : (0:ℝ) ∈ E) (h2 : (2:ℝ) ∈ E) (hE : ∀ e ∈ E, 0 ≤ e)
    {ε Δ : ℝ} (hε : 0 < ε) (hΔ : 0 < Δ) :
    Fp E ε Δ 2 ≤ E.card * (Δ / ε) + (E.card : ℝ) ^ 2 * (2 * (Δ / ε) + 8) := by
  set N := ⌊2 / Δ⌋₊
  have hgrid : ∀ k ∈ range (N + 1), 0 ≤ (k : ℝ) * Δ ∧ (k : ℝ) * Δ ≤ 2 := by
    intro k hk
    refine ⟨by positivity, ?_⟩
    have : k ≤ N := by rw [Finset.mem_range] at hk; omega
    have := (Nat.le_floor_iff (by positivity : 0 ≤ 2 / Δ)).1 this
    rw [le_div_iff₀ hΔ] at this; exact this
  have hF : Fp E ε Δ 2 = ∑ k ∈ range (N + 1), Δ / gg E ε (k * Δ) := by
    unfold Fp
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [if_pos (hgrid k hk).2]
  set T1 : ℕ → ℝ := fun k => ∑ e ∈ E, if (k : ℝ) * Δ = e then Δ / ε else 0
  set T2 : ℕ → ℝ := fun k => ∑ s ∈ Seg E,
    if s.1 < (k : ℝ) * Δ ∧ (k : ℝ) * Δ < s.2 then
      Δ / Real.sqrt (ε ^ 2 + ((k : ℝ) * Δ - s.1) * (s.2 - (k : ℝ) * Δ)) else 0
  have T1nn : ∀ k, 0 ≤ T1 k := fun k => Finset.sum_nonneg fun e _ => by
    split_ifs; positivity; exact le_rfl
  have T2nn : ∀ k, 0 ≤ T2 k := fun k => Finset.sum_nonneg fun s _ => by
    split_ifs; exact div_nonneg hΔ.le (Real.sqrt_nonneg _); exact le_rfl
  have hpt : ∀ k ∈ range (N + 1), Δ / gg E ε (k * Δ) ≤ T1 k + T2 k := by
    intro k hk
    obtain ⟨ht0, ht2⟩ := hgrid k hk
    set t := (k : ℝ) * Δ
    by_cases htE : t ∈ E
    · have : Δ / gg E ε t ≤ Δ / ε :=
        div_le_div_of_nonneg_left hΔ.le hε (gg_ge h0 h2 hε ht0 ht2)
      have h1 : Δ / ε ≤ T1 k := by
        have := Finset.single_le_sum (f := fun e => if t = e then Δ / ε else 0)
          (fun e _ => by split_ifs <;> first | positivity | exact le_rfl) htE
        simp only [↓reduceIte] at this
        exact this
      linarith [T2nn k]
    · obtain ⟨hl, hl1, -, -⟩ := lo_spec h0 h2 ht0
      obtain ⟨hh, hh1, -, -⟩ := hi_spec h0 h2 ht2
      have hl' : lo E t < t := lt_of_le_of_ne hl1 (fun h => htE (h ▸ hl))
      have hh' : t < hi E t := lt_of_le_of_ne hh1 (fun h => htE (h ▸ hh))
      have hs : (lo E t, hi E t) ∈ Seg E := by
        unfold Seg
        rw [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hl, hh⟩, hl'.trans hh', fun x hx => no_between h0 h2 ht0 ht2 x hx⟩
      have h1 : Δ / gg E ε t ≤ T2 k := by
        have := Finset.single_le_sum (f := fun s : ℝ × ℝ =>
          if s.1 < t ∧ t < s.2 then Δ / Real.sqrt (ε ^ 2 + (t - s.1) * (s.2 - t)) else 0)
          (fun s _ => by
            split_ifs
            · exact div_nonneg hΔ.le (Real.sqrt_nonneg _)
            · exact le_rfl) hs
        simp only [hl', hh', and_self, if_true] at this
        unfold gg hg
        exact this
      linarith [T1nn k]
  rw [hF]
  calc ∑ k ∈ range (N + 1), Δ / gg E ε (k * Δ) ≤ ∑ k ∈ range (N + 1), (T1 k + T2 k) :=
        Finset.sum_le_sum hpt
    _ = ∑ k ∈ range (N + 1), T1 k + ∑ k ∈ range (N + 1), T2 k := Finset.sum_add_distrib
    _ ≤ E.card * (Δ / ε) + (E.card : ℝ) ^ 2 * (2 * (Δ / ε) + 8) := by
        gcongr
        · simp only [T1]
          rw [Finset.sum_comm]
          calc ∑ e ∈ E, ∑ k ∈ range (N + 1), (if (k : ℝ) * Δ = e then Δ / ε else 0)
              ≤ ∑ _e ∈ E, Δ / ε := by
                refine Finset.sum_le_sum fun e _ => ?_
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
                have : ((range (N + 1)).filter (fun k : ℕ => (k : ℝ) * Δ = e)).card ≤ 1 := by
                  apply Finset.card_le_one.2
                  intro a ha b hb
                  rw [Finset.mem_filter] at ha hb
                  have : (a : ℝ) * Δ = b * Δ := ha.2.trans hb.2.symm
                  exact_mod_cast mul_right_cancel₀ hΔ.ne' this
                have : (((range (N + 1)).filter (fun k : ℕ => (k : ℝ) * Δ = e)).card : ℝ) ≤ 1 := by
                  exact_mod_cast this
                nlinarith [show 0 ≤ Δ / ε by positivity]
            _ = E.card * (Δ / ε) := by simp
        · simp only [T2]
          rw [Finset.sum_comm]
          calc ∑ s ∈ Seg E, ∑ k ∈ range (N + 1),
                (if s.1 < (k : ℝ) * Δ ∧ (k : ℝ) * Δ < s.2 then
                  Δ / Real.sqrt (ε ^ 2 + ((k : ℝ) * Δ - s.1) * (s.2 - (k : ℝ) * Δ)) else 0)
              ≤ ∑ _s ∈ Seg E, (2 * (Δ / ε) + 8) := by
                refine Finset.sum_le_sum fun s hs => ?_
                unfold Seg at hs
                rw [Finset.mem_filter, Finset.mem_product] at hs
                rw [← Finset.sum_filter]
                exact seg_bound ε Δ hε hΔ s.1 s.2 (hE _ hs.1.1) hs.2.1 N
            _ = (Seg E).card * (2 * (Δ / ε) + 8) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (E.card : ℝ) ^ 2 * (2 * (Δ / ε) + 8) := by
                apply mul_le_mul_of_nonneg_right _ (by positivity)
                have : (Seg E).card ≤ E.card ^ 2 := by
                  unfold Seg
                  refine (Finset.card_filter_le _ _).trans ?_
                  rw [Finset.card_product, sq]
                exact_mod_cast this

end

end Erdos1088
