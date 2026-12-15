import Erdos1088.Rect2

/-!
# Theorem 3: matrices covered by row and column functions

If `M` has rank at most `r` and is covered by `k` types on a rectangle, then on a subrectangle
retaining a `1 / C₃(k, r)` fraction of each side, `M` agrees with a single type.
-/

open Finset

namespace Erdos1088

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- types are compared classically -/
noncomputable instance decEqTy : DecidableEq (Ty α β) := Classical.decEq _

/-- `M` is covered by the types `T` on `I × J` -/
def Covers (M : α → β → ℝ) (T : Finset (Ty α β)) (I : Finset α) (J : Finset β) : Prop :=
  ∀ i ∈ I, ∀ j ∈ J, ∃ τ ∈ T, M i j = ev τ i j

/-- `M` agrees with a single type of `T` on `I × J` -/
def Single (M : α → β → ℝ) (T : Finset (Ty α β)) (I : Finset α) (J : Finset β) : Prop :=
  ∃ τ ∈ T, ∀ i ∈ I, ∀ j ∈ J, M i j = ev τ i j

/-- entrywise inverse of a type -/
noncomputable def Ty.inv : Ty α β → Ty α β
  | Sum.inl f => Sum.inl (fun i => (f i)⁻¹)
  | Sum.inr g => Sum.inr (fun j => (g j)⁻¹)

@[simp] lemma ev_inv (t : Ty α β) (i : α) (j : β) : ev (Ty.inv t) i j = (ev t i j)⁻¹ := by
  rcases t with f | g <;> rfl

/-- clamping to `[0, 2]` -/
noncomputable def clamp (x : ℝ) : ℝ := max 0 (min x 2)

lemma clamp_nonneg (x : ℝ) : 0 ≤ clamp x := le_max_left _ _

lemma clamp_lip {x y : ℝ} (h : x ≤ y) : clamp y ≤ clamp x + (y - x) := by
  unfold clamp
  apply max_le
  · have := le_max_left 0 (min x 2); linarith
  · have h1 : min y 2 ≤ min x 2 + (y - x) := by
      rw [← min_add_add_right]; exact min_le_min (by linarith) (by linarith)
    have := le_max_right 0 (min x 2); linarith

lemma gap_of {E : Finset ℝ} {ε l z : ℝ} (hε : 0 ≤ ε) (hz0 : 0 ≤ z) (hz2 : z ≤ 2) (hl : l ≤ z)
    (hu : z ≤ l + ε) (hcl : clamp l ∈ E) (hch : clamp (l + ε) ∈ E) : Gap E ε z := by
  intro e he e' he' hez hze'
  have hcl1 : clamp l ≤ z := by unfold clamp; apply max_le hz0; exact (min_le_left _ _).trans hl
  have hch1 : z ≤ clamp (l + ε) := by
    unfold clamp; apply le_max_of_le_right; exact le_min hu hz2
  have hlen : clamp (l + ε) - clamp l ≤ ε := by
    have := clamp_lip (show l ≤ l + ε by linarith)
    linarith
  by_cases h1 : e < clamp l
  · exact Or.inr ⟨clamp l, hcl, h1, lt_of_le_of_lt hcl1 hze'⟩
  by_cases h2 : clamp (l + ε) < e'
  · exact Or.inr ⟨clamp (l + ε), hch, lt_of_lt_of_le hez hch1, h2⟩
  push_neg at h1 h2
  left; linarith

/-- the bin count used for confinement -/
def Kb (R0 : ℕ) : ℕ := 128 * (Nat.sqrt R0 + 1) + 1

/-- the cost of one round -/
def costR (k r : ℕ) : ℕ :=
  2 ^ k * 2 ^ k * 4 * (Kb (r + 1) ^ 2) ^ k * 2 * 2 ^ (NL (r + 1) (2 * k + 2) + 1) * (k + 2)

lemma costR_pos (k r : ℕ) : 1 ≤ costR k r := by
  unfold costR Kb; apply Nat.one_le_iff_ne_zero.2; positivity

lemma NL_mono (R0 : ℕ) {m m' : ℕ} (h : m ≤ m') : NL R0 m ≤ NL R0 m' := by
  unfold NL; gcongr

lemma costR_mono (r : ℕ) {k k' : ℕ} (h : k ≤ k') : costR k r ≤ costR k' r := by
  unfold costR
  have hK : 1 ≤ Kb (r + 1) ^ 2 := Nat.one_le_iff_ne_zero.2 (by unfold Kb; positivity)
  gcongr
  all_goals first | exact NL_mono _ (by omega) | norm_num

lemma covers_mono {M : α → β → ℝ} {T : Finset (Ty α β)} {I I' : Finset α} {J J' : Finset β}
    (h : Covers M T I J) (hI : I' ⊆ I) (hJ : J' ⊆ J) : Covers M T I' J' :=
  fun i hi j hj => h i (hI hi) j (hJ hj)

/-- a single row: pigeonhole over the types -/
lemma single_row (M : α → β → ℝ) (T : Finset (Ty α β)) (I : Finset α) (J : Finset β)
    (hI : I.card = 1) (hJ : J.Nonempty) (hcov : Covers M T I J) :
    ∃ J', Sub I J T.card I J' ∧ Single M T I J' := by
  classical
  obtain ⟨i0, rfl⟩ := Finset.card_eq_one.1 hI
  obtain ⟨j1, hj1⟩ := hJ
  obtain ⟨τ1, hτ1, -⟩ := hcov i0 (Finset.mem_singleton_self _) j1 hj1
  let f : β → Ty α β := fun j =>
    if h : ∃ τ ∈ T, M i0 j = ev τ i0 j then h.choose else τ1
  have hf : ∀ j ∈ J, f j ∈ T ∧ M i0 j = ev (f j) i0 j := by
    intro j hj
    have h := hcov i0 (Finset.mem_singleton_self _) j hj
    simp only [f, dif_pos h]
    exact h.choose_spec
  obtain ⟨τ, hτ, hc, hne⟩ := pigeon J T f (fun j hj => (hf j hj).1) ⟨j1, hj1⟩
  have hT1 : 1 ≤ T.card := Finset.card_pos.2 ⟨τ, hτ⟩
  refine ⟨_, Sub.cols (Finset.filter_subset _ _) hne (by simp) hc hT1, τ, hτ, ?_⟩
  intro i hi j hj
  rw [Finset.mem_singleton] at hi
  subst hi
  rw [Finset.mem_filter] at hj
  rw [← hj.2]
  exact (hf j hj.1).2

/-- a single column -/
lemma single_col (M : α → β → ℝ) (T : Finset (Ty α β)) (I : Finset α) (J : Finset β)
    (hJ : J.card = 1) (hI : I.Nonempty) (hcov : Covers M T I J) :
    ∃ I', Sub I J T.card I' J ∧ Single M T I' J := by
  classical
  obtain ⟨j0, rfl⟩ := Finset.card_eq_one.1 hJ
  obtain ⟨i1, hi1⟩ := hI
  obtain ⟨τ1, hτ1, -⟩ := hcov i1 hi1 j0 (Finset.mem_singleton_self _)
  let f : α → Ty α β := fun i =>
    if h : ∃ τ ∈ T, M i j0 = ev τ i j0 then h.choose else τ1
  have hf : ∀ i ∈ I, f i ∈ T ∧ M i j0 = ev (f i) i j0 := by
    intro i hi
    have h := hcov i hi j0 (Finset.mem_singleton_self _)
    simp only [f, dif_pos h]
    exact h.choose_spec
  obtain ⟨τ, hτ, hc, hne⟩ := pigeon I T f (fun i hi => (hf i hi).1) ⟨i1, hi1⟩
  have hT1 : 1 ≤ T.card := Finset.card_pos.2 ⟨τ, hτ⟩
  refine ⟨_, Sub.rows (Finset.filter_subset _ _) hne (by simp) hc hT1, τ, hτ, ?_⟩
  intro i hi j hj
  rw [Finset.mem_singleton] at hj
  subst hj
  rw [Finset.mem_filter] at hi
  rw [← hi.2]
  exact (hf i hi.1).2

set_option maxHeartbeats 3200000 in
/-- **one round**: either a single type, or one type can be discarded -/
theorem round (M : α → β → ℝ) (r : ℕ) (hM : RankLE M r) (T : Finset (Ty α β))
    (I : Finset α) (J : Finset β) (hI : I.Nonempty) (hJ : J.Nonempty) (hcov : Covers M T I J) :
    ∃ I' J', Sub I J (costR T.card r) I' J' ∧
      (Single M T I' J' ∨ ∃ τ0 ∈ T, Covers M (T.erase τ0) I' J') := by
  classical
  obtain ⟨i00, hi00⟩ := hI
  obtain ⟨j00, hj00⟩ := hJ
  have hTne : T.Nonempty := by
    obtain ⟨τ, hτ, -⟩ := hcov i00 hi00 j00 hj00; exact ⟨τ, hτ⟩
  have hI : I.Nonempty := ⟨i00, hi00⟩
  have hJ : J.Nonempty := ⟨j00, hj00⟩
  set k := T.card
  -- the extreme types
  obtain ⟨I1, J1, hs1, a, ha, hmin⟩ := tournament T hTne I J hI hJ
  obtain ⟨I2, J2, hs2, b, hb, hmax⟩ := tournament_max T hTne I1 J1 hs1.2.2.1 hs1.2.2.2.1
  have hab : ∀ i ∈ I2, ∀ j ∈ J2, ev a i j ≤ ev b i j := fun i hi j hj =>
    hmin b hb i (hs2.1 hi) j (hs2.2.1 hj)
  have hcov2 := covers_mono hcov (hs2.1.trans hs1.1) (hs2.2.1.trans hs1.2.1)
  -- normalize
  obtain ⟨I3, J3, hs3, hnorm⟩ := normalize a b I2 J2 hs2.2.2.1 hs2.2.2.2.1 hab
  have hs13 := (hs1.trans hs2).trans hs3
  have hK2 : 1 ≤ Kb (r + 1) ^ 2 := Nat.one_le_iff_ne_zero.2 (by unfold Kb; positivity)
  have hcostge : 2 ^ k * 2 ^ k * 4 ≤ costR k r := by
    unfold costR
    have h1 : 1 ≤ (Kb (r + 1) ^ 2) ^ k := Nat.one_le_pow _ _ hK2
    have h2 : 1 ≤ 2 ^ (NL (r + 1) (2 * k + 2) + 1) := Nat.one_le_two_pow
    have h3 : 1 ≤ k + 2 := by omega
    calc 2 ^ k * 2 ^ k * 4 = 2 ^ k * 2 ^ k * 4 * 1 * 1 * 1 * 1 := by ring
      _ ≤ 2 ^ k * 2 ^ k * 4 * (Kb (r + 1) ^ 2) ^ k * 2 * 2 ^ (NL (r + 1) (2 * k + 2) + 1)
          * (k + 2) := by gcongr <;> omega
  rcases hnorm with heq | ⟨Q, hQ⟩
  · refine ⟨I3, J3, hs13.mono hcostge, Or.inl ⟨a, ha, fun i hi j hj => ?_⟩⟩
    obtain ⟨τ, hτ, hMτ⟩ := hcov2 i (hs3.1 hi) j (hs3.2.1 hj)
    have h1 := hmin τ hτ i (hs2.1 (hs3.1 hi)) j (hs2.2.1 (hs3.2.1 hj))
    have h2 := hmax τ hτ i (hs3.1 hi) j (hs3.2.1 hj)
    have h3 := heq i hi j hj
    linarith
  -- the normalized matrix
  set R0 := r + 1
  set A : α → β → ℝ := fun i j => (M i j - ev a i j) / ev Q i j
  set Fn : Ty α β → α → β → ℝ := fun τ i j => (ev τ i j - ev a i j) / ev Q i j
  have hA : RankLE A R0 := by
    have := (hM.sub (rankLE_ev a)).mul (rankLE_ev (Ty.inv Q))
    simp only [mul_one] at this
    exact this.congr (fun i j => by simp [A, div_eq_mul_inv])
  have hFn : ∀ τ ∈ T, RankLE (Fn τ) 2 := fun τ _ => by
    have := ((rankLE_ev τ).sub (rankLE_ev a)).mul (rankLE_ev (Ty.inv Q))
    exact this.congr (fun i j => by simp [Fn, div_eq_mul_inv])
  have hcov3 := covers_mono hcov2 hs3.1 hs3.2.1
  have hFr : ∀ τ ∈ T, ∀ i ∈ I3, ∀ j ∈ J3, 0 ≤ Fn τ i j ∧ Fn τ i j ≤ 2 := by
    intro τ hτ i hi j hj
    obtain ⟨hQ0, hQ1, hQ2⟩ := hQ i hi j hj
    have h1 := hmin τ hτ i (hs2.1 (hs3.1 hi)) j (hs2.2.1 (hs3.2.1 hj))
    have h2 := hmax τ hτ i (hs3.1 hi) j (hs3.2.1 hj)
    simp only [Fn]
    constructor
    · exact div_nonneg (by linarith) hQ0.le
    · rw [div_le_iff₀ hQ0]; linarith
  have hAF : ∀ i ∈ I3, ∀ j ∈ J3, ∃ τ ∈ T, A i j = Fn τ i j := by
    intro i hi j hj
    obtain ⟨τ, hτ, h⟩ := hcov3 i hi j hj
    exact ⟨τ, hτ, by simp only [A, Fn, h]⟩
  -- confine every normalized type
  set ε := epsR R0
  have hε : 0 < ε := epsR_pos R0
  set w := ε / 8
  have hw : 0 < w := by positivity
  have hw5 : 5 * w ≤ ε := by simp only [w]; linarith
  have hKw : 2 / w < Kb R0 := by
    have hs := sR_le R0
    have hεdef : ε = 1 / (8 * sR R0) := rfl
    have hsR := sR_ge R0
    have : 2 / w = 128 * sR R0 := by
      simp only [w, hεdef]; field_simp; ring
    rw [this]; unfold Kb; push_cast at hs ⊢; linarith
  obtain ⟨I4, J4, hs4, m, hm⟩ := confine_all T Fn hFn I3 J3 hs3.2.2.1 hs3.2.2.2.1 hFr hw
    (Kb R0) hKw
  -- breakpoints
  set E : Finset ℝ := ({0, 2} : Finset ℝ) ∪ T.image (fun τ => clamp (m τ)) ∪
    T.image (fun τ => clamp (m τ + ε))
  have h0 : (0:ℝ) ∈ E := by simp [E]
  have h2 : (2:ℝ) ∈ E := by simp [E]
  have hEnn : ∀ e ∈ E, 0 ≤ e := by
    intro e he
    simp only [E, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image] at he
    rcases he with ((h | h) | ⟨τ, -, h⟩) | ⟨τ, -, h⟩
    · rw [h]
    · rw [h]; norm_num
    · rw [← h]; exact clamp_nonneg _
    · rw [← h]; exact clamp_nonneg _
  have hEc : E.card ≤ 2 * k + 2 := by
    calc E.card ≤ (({0, 2} : Finset ℝ) ∪ T.image (fun τ => clamp (m τ))).card +
          (T.image (fun τ => clamp (m τ + ε))).card := Finset.card_union_le _ _
      _ ≤ (({0, 2} : Finset ℝ)).card + (T.image (fun τ => clamp (m τ))).card +
          (T.image (fun τ => clamp (m τ + ε))).card := by
            gcongr; exact Finset.card_union_le _ _
      _ ≤ 2 + k + k := by
            gcongr
            · exact Finset.card_le_two
            · exact Finset.card_image_le
            · exact Finset.card_image_le
      _ = 2 * k + 2 := by ring
  have hεeq : 1 / (8 * Real.sqrt ((R0 : ℝ) + 1)) = ε := rfl
  have hgap4 : ∀ i ∈ I4, ∀ j ∈ J4, Gap E (1 / (8 * Real.sqrt ((R0 : ℝ) + 1))) (A i j) := by
    intro i hi j hj
    rw [hεeq]
    obtain ⟨τ, hτ, hAτ⟩ := hAF i (hs4.1 hi) j (hs4.2.1 hj)
    have hr := hFr τ hτ i (hs4.1 hi) j (hs4.2.1 hj)
    have hmm := hm τ hτ i hi j hj
    rw [hAτ]
    refine gap_of hε.le hr.1 hr.2 hmm.1 (by linarith [hmm.2, hw5]) ?_ ?_
    · simp only [E, Finset.mem_union, Finset.mem_image]; exact Or.inl (Or.inr ⟨τ, hτ, rfl⟩)
    · simp only [E, Finset.mem_union, Finset.mem_image]; exact Or.inr ⟨τ, hτ, rfl⟩
  have hAr4 : ∀ i ∈ I4, ∀ j ∈ J4, 0 ≤ A i j ∧ A i j ≤ 2 := by
    intro i hi j hj
    obtain ⟨τ, hτ, hAτ⟩ := hAF i (hs4.1 hi) j (hs4.2.1 hj)
    rw [hAτ]; exact hFr τ hτ i (hs4.1 hi) j (hs4.2.1 hj)
  -- trim to powers of two
  obtain ⟨I5, hI5, hI5c, hI5le⟩ := trim I4 hs4.2.2.1
  obtain ⟨J5, hJ5, hJ5c, hJ5le⟩ := trim J4 hs4.2.2.2.1
  set x := Nat.log 2 I4.card
  set y := Nat.log 2 J4.card
  have hs5 : Sub I4 J4 2 I5 J5 := ⟨hI5, hJ5, Finset.card_pos.1 (by rw [hI5c]; positivity),
    Finset.card_pos.1 (by rw [hJ5c]; positivity), hI5le, hJ5le⟩
  -- Lemma 2
  obtain ⟨I6, hI6, J6, hJ6, t, ht, htx, hty, hI6c, hJ6c, hterm⟩ :=
    lemma2 E h0 h2 hEnn A R0 hA I5 J5 (fun i hi j hj => hAr4 i (hI5 hi) j (hJ5 hj))
      (fun i hi j hj => hgap4 i (hI5 hi) j (hJ5 hj)) x y hI5c hJ5c
  have hNL : NL R0 E.card ≤ NL R0 (2 * k + 2) := NL_mono _ hEc
  set c6 := 2 ^ (NL R0 (2 * k + 2) + 1)
  have hs6 : Sub I5 J5 c6 I6 J6 := by
    refine ⟨hI6, hJ6, Finset.card_pos.1 (by rw [hI6c]; positivity),
      Finset.card_pos.1 (by rw [hJ6c]; positivity), ?_, ?_⟩
    · rw [hI5c, hI6c]
      calc 2 ^ x = 2 ^ t * 2 ^ (x - t) := by rw [← pow_add]; congr 1; omega
        _ ≤ c6 * 2 ^ (x - t) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num)
            (by omega))
    · rw [hJ5c, hJ6c]
      calc 2 ^ y = 2 ^ t * 2 ^ (y - t) := by rw [← pow_add]; congr 1; omega
        _ ≤ c6 * 2 ^ (y - t) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num)
            (by omega))
  have hs16 := ((hs13.trans hs4).trans hs5).trans hs6
  have hcov6 : Covers M T I6 J6 :=
    covers_mono hcov3 ((hI6.trans hI5).trans hs4.1) ((hJ6.trans hJ5).trans hs4.2.1)
  have hfinal : ∀ c7 : ℕ, c7 ≤ k + 2 →
      2 ^ k * 2 ^ k * 4 * (Kb R0 ^ 2) ^ k * 2 * c6 * c7 ≤ costR k r := by
    intro c7 hc7
    unfold costR
    gcongr
  -- finishing
  by_cases hxt : x = t
  · obtain ⟨J7, hs7, hsingle⟩ := single_row M T I6 J6 (by rw [hI6c, hxt, Nat.sub_self, pow_zero])
      hs6.2.2.2.1 hcov6
    exact ⟨I6, J7, (hs16.trans hs7).mono (hfinal k (by omega)), Or.inl hsingle⟩
  by_cases hyt : y = t
  · obtain ⟨I7, hs7, hsingle⟩ := single_col M T I6 J6 (by rw [hJ6c, hyt, Nat.sub_self, pow_zero])
      hs6.2.2.1 hcov6
    exact ⟨I7, J6, (hs16.trans hs7).mono (hfinal k (by omega)), Or.inl hsingle⟩
  have hv : var A I6 J6 ≤ ε ^ 2 := by
    rcases hterm with h | h | h
    · exact absurd h hxt
    · exact absurd h hyt
    · exact h
  -- the last halving of Lemma 1
  have hIa : I6.card = 2 * 2 ^ (x - t - 1) := by
    rw [hI6c, ← pow_succ']; congr 1; omega
  have hJa : J6.card = 2 * 2 ^ (y - t - 1) := by
    rw [hJ6c, ← pow_succ']; congr 1; omega
  obtain ⟨I7, hI7, J7, hJ7, hI7c, hJ7c, hent, -⟩ :=
    lemma1 A R0 hA I6 J6 (2 ^ (x - t - 1)) (2 ^ (y - t - 1)) Nat.one_le_two_pow
      Nat.one_le_two_pow hIa hJa
  have hI7ne := half_nonempty _ Nat.one_le_two_pow hIa hI7c
  have hJ7ne := half_nonempty _ Nat.one_le_two_pow hJa hJ7c
  have hs7 : Sub I6 J6 2 I7 J7 := ⟨hI7, hJ7, hI7ne, hJ7ne, by omega, by omega⟩
  have hs17 := (hs16.trans hs7).mono (hfinal 2 (by omega))
  have hquarter : 2 * Real.sqrt ((R0 : ℝ) + 1) * Real.sqrt (var A I6 J6) ≤ 1 / 4 := by
    have h1 : Real.sqrt (var A I6 J6) ≤ ε := by
      rw [show ε = Real.sqrt (ε ^ 2) from (Real.sqrt_sq hε.le).symm]
      exact Real.sqrt_le_sqrt hv
    have h2 : Real.sqrt ((R0 : ℝ) + 1) * ε = 1 / 8 := by
      have : Real.sqrt ((R0 : ℝ) + 1) = sR R0 := rfl
      rw [this]
      have := sR_ge R0
      have hε' : ε = 1 / (8 * sR R0) := rfl
      rw [hε']
      field_simp
    have h3 : 0 ≤ Real.sqrt ((R0 : ℝ) + 1) := Real.sqrt_nonneg _
    calc 2 * Real.sqrt ((R0 : ℝ) + 1) * Real.sqrt (var A I6 J6) ≤
        2 * Real.sqrt ((R0 : ℝ) + 1) * ε := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2 * (Real.sqrt ((R0 : ℝ) + 1) * ε) := by ring
      _ = 1 / 4 := by rw [h2]; norm_num
  have hcov7 := covers_mono hcov6 hI7 hJ7
  have hclose : ∀ i ∈ I7, ∀ j ∈ J7, |A i j - mean A I6 J6| ≤ 1 / 4 :=
    fun i hi j hj => (hent i hi j hj).trans hquarter
  refine ⟨I7, J7, hs17, Or.inr ?_⟩
  by_cases hex : ∃ i ∈ I7, ∃ j ∈ J7, M i j = ev a i j
  · obtain ⟨i1, hi1, j1, hj1, hMa⟩ := hex
    refine ⟨b, hb, fun i hi j hj => ?_⟩
    obtain ⟨τ, hτ, hMτ⟩ := hcov7 i hi j hj
    refine ⟨τ, Finset.mem_erase.2 ⟨fun hτb => ?_, hτ⟩, hMτ⟩
    subst hτb
    have hA1 : A i1 j1 = 0 := by simp only [A, hMa, sub_self, zero_div]
    have hii : i ∈ I3 := hs4.1 (hI5 (hI6 (hI7 hi)))
    have hjj : j ∈ J3 := hs4.2.1 (hJ5 (hJ6 (hJ7 hj)))
    obtain ⟨hQ0, hQ1, -⟩ := hQ i hii j hjj
    have hA2 : 1 ≤ A i j := by
      simp only [A, hMτ]; rw [le_div_iff₀ hQ0]; linarith
    have c1 := abs_le.1 (hclose i1 hi1 j1 hj1)
    have c2 := abs_le.1 (hclose i hi j hj)
    linarith [c1.1, c1.2, c2.1, c2.2]
  · push_neg at hex
    refine ⟨a, ha, fun i hi j hj => ?_⟩
    obtain ⟨τ, hτ, hMτ⟩ := hcov7 i hi j hj
    refine ⟨τ, Finset.mem_erase.2 ⟨fun hτa => hex i hi j hj (by subst hτa; exact hMτ), hτ⟩, hMτ⟩

/-- the cost of Theorem 3 -/
def cost3 (k r : ℕ) : ℕ := costR k r ^ k

/-- **Theorem 3.** -/
theorem thm3 (M : α → β → ℝ) (r : ℕ) (hM : RankLE M r) :
    ∀ (n : ℕ) (T : Finset (Ty α β)), T.card ≤ n → ∀ (I : Finset α) (J : Finset β),
      I.Nonempty → J.Nonempty → Covers M T I J →
      ∃ I' J', Sub I J (cost3 n r) I' J' ∧ Single M T I' J' := by
  intro n
  induction n with
  | zero =>
    intro T hT I J hI hJ hcov
    obtain ⟨i, hi⟩ := hI
    obtain ⟨j, hj⟩ := hJ
    obtain ⟨τ, hτ, -⟩ := hcov i hi j hj
    have : T = ∅ := Finset.card_eq_zero.1 (by omega)
    simp [this] at hτ
  | succ n ih =>
    intro T hT I J hI hJ hcov
    obtain ⟨I1, J1, hs1, hres⟩ := round M r hM T I J hI hJ hcov
    have hc1 : costR T.card r ≤ costR (n + 1) r := costR_mono r hT
    have hpow : costR (n + 1) r * cost3 n r ≤ cost3 (n + 1) r := by
      unfold cost3
      rw [pow_succ']
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (costR_mono r (by omega)) n)
    rcases hres with hsingle | ⟨τ0, hτ0, hcov'⟩
    · refine ⟨I1, J1, hs1.mono ?_, hsingle⟩
      calc costR T.card r ≤ costR (n + 1) r := hc1
        _ = costR (n + 1) r * 1 := by ring
        _ ≤ costR (n + 1) r * cost3 n r := Nat.mul_le_mul_left _
            (Nat.one_le_pow _ _ (costR_pos n r))
        _ ≤ cost3 (n + 1) r := hpow
    · have hcard : (T.erase τ0).card ≤ n := by
        rw [Finset.card_erase_of_mem hτ0]; omega
      obtain ⟨I2, J2, hs2, τ, hτ, hagree⟩ :=
        ih (T.erase τ0) hcard I1 J1 hs1.2.2.1 hs1.2.2.2.1 hcov'
      refine ⟨I2, J2, (hs1.trans hs2).mono ?_, τ, Finset.mem_of_mem_erase hτ, hagree⟩
      exact (Nat.mul_le_mul_right _ hc1).trans hpow

end Erdos1088
