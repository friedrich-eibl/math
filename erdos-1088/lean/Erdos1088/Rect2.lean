import Erdos1088.Rect1

/-!
# Theorem 3, part 2: normalizing the range and confining each type
-/

open Finset

namespace Erdos1088

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- the conclusion of the normalization step for a fixed type `Q` -/
def NormQ (a b Q : Ty α β) (I : Finset α) (J : Finset β) : Prop :=
  ∀ i ∈ I, ∀ j ∈ J, 0 < ev Q i j ∧ ev Q i j ≤ ev b i j - ev a i j ∧
    ev b i j - ev a i j ≤ 2 * ev Q i j

lemma qsplit (a b Q : Ty α β) (I : Finset α) (J : Finset β) (hI : I.Nonempty) (hJ : J.Nonempty)
    (h : ∀ i ∈ I, ∀ j ∈ J, 0 ≤ ev Q i j ∧ ev Q i j ≤ ev b i j - ev a i j ∧
      ev b i j - ev a i j ≤ 2 * ev Q i j) :
    ∃ I' J', Sub I J 2 I' J' ∧
      ((∀ i ∈ I', ∀ j ∈ J', ev a i j = ev b i j) ∨ NormQ a b Q I' J') := by
  rcases Q with q | q
  · rcases half_split I (fun i => q i = 0) with h' | h'
    · refine ⟨_, J, Sub.rows (Finset.filter_subset _ _) (nonempty_of_card_le hI h') hJ h'
        (by norm_num), Or.inl ?_⟩
      intro i hi j hj
      rw [Finset.mem_filter] at hi
      have := h i hi.1 j hj
      simp only [ev_inl, hi.2] at this
      linarith [this.2.1, this.2.2]
    · refine ⟨_, J, Sub.rows (Finset.filter_subset _ _) (nonempty_of_card_le hI h') hJ h'
        (by norm_num), Or.inr ?_⟩
      intro i hi j hj
      rw [Finset.mem_filter] at hi
      have := h i hi.1 j hj
      exact ⟨lt_of_le_of_ne this.1 (Ne.symm hi.2), this.2⟩
  · rcases half_split J (fun j => q j = 0) with h' | h'
    · refine ⟨I, _, Sub.cols (Finset.filter_subset _ _) (nonempty_of_card_le hJ h') hI h'
        (by norm_num), Or.inl ?_⟩
      intro i hi j hj
      rw [Finset.mem_filter] at hj
      have := h i hi j hj.1
      simp only [ev_inr, hj.2] at this
      linarith [this.2.1, this.2.2]
    · refine ⟨I, _, Sub.cols (Finset.filter_subset _ _) (nonempty_of_card_le hJ h') hI h'
        (by norm_num), Or.inr ?_⟩
      intro i hi j hj
      rw [Finset.mem_filter] at hj
      have := h i hi j hj.1
      exact ⟨lt_of_le_of_ne this.1 (Ne.symm hj.2), this.2⟩

lemma qsplit' (a b Q : Ty α β) (I : Finset α) (J : Finset β) (hI : I.Nonempty)
    (hJ : J.Nonempty) (c : ℕ) (I1 : Finset α) (J1 : Finset β) (hs : Sub I J c I1 J1)
    (h : ∀ i ∈ I1, ∀ j ∈ J1, 0 ≤ ev Q i j ∧ ev Q i j ≤ ev b i j - ev a i j ∧
      ev b i j - ev a i j ≤ 2 * ev Q i j) :
    ∃ I' J', Sub I J (c * 2) I' J' ∧
      ((∀ i ∈ I', ∀ j ∈ J', ev a i j = ev b i j) ∨ ∃ Q, NormQ a b Q I' J') := by
  obtain ⟨I', J', hs', h'⟩ := qsplit a b Q I1 J1 hs.2.2.1 hs.2.2.2.1 h
  exact ⟨I', J', hs.trans hs', h'.imp id (fun h => ⟨Q, h⟩)⟩

/-- **normalization**: a type `Q` of size comparable to `b - a` -/
lemma normalize (a b : Ty α β) (I : Finset α) (J : Finset β) (hI : I.Nonempty)
    (hJ : J.Nonempty) (hab : ∀ i ∈ I, ∀ j ∈ J, ev a i j ≤ ev b i j) :
    ∃ I' J', Sub I J 4 I' J' ∧
      ((∀ i ∈ I', ∀ j ∈ J', ev a i j = ev b i j) ∨ ∃ Q, NormQ a b Q I' J') := by
  rcases a with f | f <;> rcases b with g | g
  · have := qsplit' (Sum.inl f) (Sum.inl g) (Sum.inl (fun i => g i - f i)) I J hI hJ 2 I J
      ((Sub.refl hI hJ).mono (by norm_num)) (fun i hi j hj => by
        have := hab i hi j hj; simp only [ev_inl] at this ⊢; constructor <;> [linarith; constructor <;> linarith])
    simpa using this
  · -- `f i ≤ g j`
    obtain ⟨i0, hi0, hmax⟩ := I.exists_max_image f hI
    set t := f i0
    obtain ⟨I1, J1, hs, hc⟩ := cmp_rc (fun i => t - f i) (fun j => g j - t) I J hI hJ
    rcases hc with hc | hc
    · exact qsplit' (Sum.inl f) (Sum.inr g) (Sum.inr (fun j => g j - t)) I J hI hJ 2 I1 J1 hs
        (fun i hi j hj => by
          have h1 := hab i0 hi0 j (hs.2.1 hj); have h2 := hmax i (hs.1 hi); have := hc i hi j hj
          simp only [ev_inl, ev_inr] at h1 ⊢
          refine ⟨by linarith, by linarith, by linarith⟩)
    · exact qsplit' (Sum.inl f) (Sum.inr g) (Sum.inl (fun i => t - f i)) I J hI hJ 2 I1 J1 hs
        (fun i hi j hj => by
          have h1 := hab i0 hi0 j (hs.2.1 hj); have h2 := hmax i (hs.1 hi); have := hc i hi j hj
          simp only [ev_inl, ev_inr] at h1 ⊢
          refine ⟨by linarith, by linarith, by linarith⟩)
  · -- `f j ≤ g i`
    obtain ⟨j0, hj0, hmax⟩ := J.exists_max_image f hJ
    set t := f j0
    obtain ⟨I1, J1, hs, hc⟩ := cmp_rc (fun i => g i - t) (fun j => t - f j) I J hI hJ
    rcases hc with hc | hc
    · exact qsplit' (Sum.inr f) (Sum.inl g) (Sum.inr (fun j => t - f j)) I J hI hJ 2 I1 J1 hs
        (fun i hi j hj => by
          have h1 := hab i (hs.1 hi) j0 hj0; have h2 := hmax j (hs.2.1 hj); have := hc i hi j hj
          simp only [ev_inl, ev_inr] at h1 ⊢
          refine ⟨by linarith, by linarith, by linarith⟩)
    · exact qsplit' (Sum.inr f) (Sum.inl g) (Sum.inl (fun i => g i - t)) I J hI hJ 2 I1 J1 hs
        (fun i hi j hj => by
          have h1 := hab i (hs.1 hi) j0 hj0; have h2 := hmax j (hs.2.1 hj); have := hc i hi j hj
          simp only [ev_inl, ev_inr] at h1 ⊢
          refine ⟨by linarith, by linarith, by linarith⟩)
  · have := qsplit' (Sum.inr f) (Sum.inr g) (Sum.inr (fun j => g j - f j)) I J hI hJ 2 I J
      ((Sub.refl hI hJ).mono (by norm_num)) (fun i hi j hj => by
        have := hab i hi j hj; simp only [ev_inr] at this ⊢; constructor <;> [linarith; constructor <;> linarith])
    simpa using this

/-! ### confinement of a rank-two matrix -/

/-- a `2 × 2` minor -/
def det2 (T : α → β → ℝ) (i1 i2 : α) (j1 j2 : β) : ℝ := T i1 j1 * T i2 j2 - T i1 j2 * T i2 j1

/-- every row is a combination of two fixed rows with coefficients in `[-1, 1]` -/
lemma row_basis (T : α → β → ℝ) (hT : RankLE T 2) (I : Finset α) (J : Finset β)
    (hI : I.Nonempty) (hJ : J.Nonempty) :
    ∃ i1 ∈ I, ∃ i2 ∈ I, ∀ i ∈ I, ∃ c1 c2 : ℝ, |c1| ≤ 1 ∧ |c2| ≤ 1 ∧
      ∀ j ∈ J, T i j = c1 * T i1 j + c2 * T i2 j := by
  obtain ⟨p, q, hpq⟩ := hT
  have hT2 : ∀ i j, T i j = p 0 i * q 0 j + p 1 i * q 1 j := fun i j => by
    rw [hpq, Fin.sum_univ_two]
  set S := (I ×ˢ I) ×ˢ (J ×ˢ J)
  have hS : S.Nonempty := (hI.product hI).product (hJ.product hJ)
  obtain ⟨⟨⟨i1, i2⟩, ⟨j1, j2⟩⟩, hmem, hmax⟩ :=
    S.exists_max_image (fun x => |det2 T x.1.1 x.1.2 x.2.1 x.2.2|) hS
  simp only [S, Finset.mem_product] at hmem
  obtain ⟨⟨hi1, hi2⟩, ⟨hj1, hj2⟩⟩ := hmem
  have hmax' : ∀ a ∈ I, ∀ b ∈ I, ∀ c ∈ J, ∀ d ∈ J,
      |det2 T a b c d| ≤ |det2 T i1 i2 j1 j2| := fun a ha b hb c hc d hd =>
    hmax ((a, b), (c, d)) (by simp [S, ha, hb, hc, hd])
  set D := det2 T i1 i2 j1 j2
  by_cases hD : D = 0
  · -- all minors vanish: rank one
    obtain ⟨⟨k1, l1⟩, hmem1, hmax1⟩ := (I ×ˢ J).exists_max_image (fun x => |T x.1 x.2|)
      (hI.product hJ)
    rw [Finset.mem_product] at hmem1
    have hmax1' : ∀ a ∈ I, ∀ b ∈ J, |T a b| ≤ |T k1 l1| := fun a ha b hb =>
      hmax1 (a, b) (Finset.mem_product.2 ⟨ha, hb⟩)
    refine ⟨k1, hmem1.1, k1, hmem1.1, fun i hi => ?_⟩
    by_cases h0 : T k1 l1 = 0
    · refine ⟨0, 0, by simp, by simp, fun j hj => ?_⟩
      have := hmax1' i hi j hj
      rw [h0, abs_zero] at this
      have : T i j = 0 := abs_nonpos_iff.1 this
      simp [this]
    · refine ⟨T i l1 / T k1 l1, 0, ?_, by simp, fun j hj => ?_⟩
      · rw [abs_div, div_le_one (abs_pos.2 h0)]; exact hmax1' i hi l1 hmem1.2
      · have hz : det2 T k1 i l1 j = 0 := by
          have := hmax' k1 hmem1.1 i hi l1 hmem1.2 j hj
          rw [hD, abs_zero] at this
          exact abs_nonpos_iff.1 this
        unfold det2 at hz
        field_simp
        linarith
  · refine ⟨i1, hi1, i2, hi2, fun i hi => ⟨det2 T i i2 j1 j2 / D, det2 T i1 i j1 j2 / D, ?_, ?_,
      fun j hj => ?_⟩⟩
    · rw [abs_div, div_le_one (abs_pos.2 hD)]; exact hmax' i hi i2 hi2 j1 hj1 j2 hj2
    · rw [abs_div, div_le_one (abs_pos.2 hD)]; exact hmax' i1 hi1 i hi j1 hj1 j2 hj2
    · field_simp
      simp only [D, det2, hT2]
      ring

lemma floor_close {w x y : ℝ} (hw : 0 < w) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ⌊x / w⌋₊ = ⌊y / w⌋₊) : |x - y| < w := by
  have h1 := Nat.floor_le (div_nonneg hx hw.le)
  have h2 := Nat.lt_floor_add_one (x / w)
  have h3 := Nat.floor_le (div_nonneg hy hw.le)
  have h4 := Nat.lt_floor_add_one (y / w)
  rw [h] at h1 h2
  have : |x / w - y / w| < 1 := by rw [abs_lt]; constructor <;> linarith
  rw [← sub_div, abs_div, abs_of_pos hw, div_lt_one hw] at this
  exact this

lemma floor_lt_of {w x : ℝ} (hw : 0 < w) (hx : 0 ≤ x) (hx2 : x ≤ 2) {K : ℕ} (hK : 2 / w < K) :
    ⌊x / w⌋₊ < K := by
  rw [Nat.floor_lt (div_nonneg hx hw.le)]
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right hx2 hw.le) hK

/-- **confinement** of a rank-two matrix with entries in `[0,2]` to an interval of length `5w` -/
lemma confine (T : α → β → ℝ) (hT : RankLE T 2) (I : Finset α) (J : Finset β)
    (hI : I.Nonempty) (hJ : J.Nonempty) (hr : ∀ i ∈ I, ∀ j ∈ J, 0 ≤ T i j ∧ T i j ≤ 2)
    {w : ℝ} (hw : 0 < w) (K : ℕ) (hK : 2 / w < K) :
    ∃ I' J', Sub I J (K ^ 2) I' J' ∧ ∃ m : ℝ, ∀ i ∈ I', ∀ j ∈ J', m ≤ T i j ∧ T i j ≤ m + 5 * w := by
  obtain ⟨i1, hi1, i2, hi2, hcomb⟩ := row_basis T hT I J hI hJ
  -- bin the columns
  obtain ⟨y, -, hJc, hJne⟩ := pigeon J (range K ×ˢ range K)
    (fun j => (⌊T i1 j / w⌋₊, ⌊T i2 j / w⌋₊))
    (fun j hj => by
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨floor_lt_of hw (hr i1 hi1 j hj).1 (hr i1 hi1 j hj).2 hK,
        floor_lt_of hw (hr i2 hi2 j hj).1 (hr i2 hi2 j hj).2 hK⟩) hJ
  set J' := J.filter (fun j => (⌊T i1 j / w⌋₊, ⌊T i2 j / w⌋₊) = y)
  have hJ'J : J' ⊆ J := Finset.filter_subset _ _
  have hclose : ∀ i ∈ I, ∀ j ∈ J', ∀ j' ∈ J', |T i j - T i j'| < 2 * w := by
    intro i hi j hj j' hj'
    obtain ⟨c1, c2, hc1, hc2, hc⟩ := hcomb i hi
    have hjj := Finset.mem_filter.1 hj
    have hjj' := Finset.mem_filter.1 hj'
    have e := hjj.2.trans hjj'.2.symm
    simp only [Prod.mk.injEq] at e
    have d1 := floor_close hw (hr i1 hi1 j hjj.1).1 (hr i1 hi1 j' hjj'.1).1 e.1
    have d2 := floor_close hw (hr i2 hi2 j hjj.1).1 (hr i2 hi2 j' hjj'.1).1 e.2
    rw [hc j hjj.1, hc j' hjj'.1]
    have : c1 * T i1 j + c2 * T i2 j - (c1 * T i1 j' + c2 * T i2 j') =
        c1 * (T i1 j - T i1 j') + c2 * (T i2 j - T i2 j') := by ring
    rw [this]
    calc |c1 * (T i1 j - T i1 j') + c2 * (T i2 j - T i2 j')| ≤
        |c1 * (T i1 j - T i1 j')| + |c2 * (T i2 j - T i2 j')| := abs_add_le _ _
      _ = |c1| * |T i1 j - T i1 j'| + |c2| * |T i2 j - T i2 j'| := by rw [abs_mul, abs_mul]
      _ < 2 * w := by
          have := abs_nonneg c1; have := abs_nonneg c2
          nlinarith [abs_nonneg (T i1 j - T i1 j'), abs_nonneg (T i2 j - T i2 j')]
  -- bin the rows by one retained column
  obtain ⟨j0, hj0⟩ := hJne
  obtain ⟨k, hk, hIc, hIne⟩ := pigeon I (range K) (fun i => ⌊T i j0 / w⌋₊)
    (fun i hi => Finset.mem_range.2 (floor_lt_of hw (hr i hi j0 (hJ'J hj0)).1
      (hr i hi j0 (hJ'J hj0)).2 hK)) hI
  set I' := I.filter (fun i => ⌊T i j0 / w⌋₊ = k)
  have hK1 : 1 ≤ K := by
    have : (0:ℝ) < K := lt_of_le_of_lt (by positivity) hK
    exact_mod_cast this
  refine ⟨I', J', ⟨Finset.filter_subset _ _, hJ'J, hIne, ⟨j0, hj0⟩, ?_, ?_⟩,
    (k : ℝ) * w - 2 * w, fun i hi j hj => ?_⟩
  · simp only [Finset.card_range] at hIc
    calc I.card ≤ K * I'.card := hIc
      _ ≤ K ^ 2 * I'.card := Nat.mul_le_mul_right _ (by nlinarith)
  · simpa [Finset.card_product, sq] using hJc
  · have hi' := Finset.mem_filter.1 hi
    have h0 := (hr i hi'.1 j0 (hJ'J hj0)).1
    have h1 := Nat.floor_le (div_nonneg h0 hw.le)
    have h2 := Nat.lt_floor_add_one (T i j0 / w)
    rw [hi'.2] at h1 h2
    rw [le_div_iff₀ hw] at h1
    rw [div_lt_iff₀ hw] at h2
    have := abs_lt.1 (hclose i hi'.1 j hj j0 hj0)
    constructor <;> nlinarith

/-- confinement of a whole family -/
lemma confine_all {ι : Type*} [DecidableEq ι] (S : Finset ι) (F : ι → α → β → ℝ)
    (hF : ∀ τ ∈ S, RankLE (F τ) 2) (I : Finset α) (J : Finset β)
    (hI : I.Nonempty) (hJ : J.Nonempty)
    (hr : ∀ τ ∈ S, ∀ i ∈ I, ∀ j ∈ J, 0 ≤ F τ i j ∧ F τ i j ≤ 2)
    {w : ℝ} (hw : 0 < w) (K : ℕ) (hK : 2 / w < K) :
    ∃ I' J', Sub I J ((K ^ 2) ^ S.card) I' J' ∧ ∃ m : ι → ℝ, ∀ τ ∈ S, ∀ i ∈ I', ∀ j ∈ J',
      m τ ≤ F τ i j ∧ F τ i j ≤ m τ + 5 * w := by
  induction S using Finset.induction_on generalizing I J with
  | empty => exact ⟨I, J, by simpa using Sub.refl hI hJ, fun _ => 0, by simp⟩
  | @insert τ S hτ ih =>
    obtain ⟨I1, J1, hs1, m, hm⟩ := ih (fun σ hσ => hF σ (Finset.mem_insert_of_mem hσ)) I J hI hJ
      (fun σ hσ => hr σ (Finset.mem_insert_of_mem hσ))
    obtain ⟨I2, J2, hs2, m', hm'⟩ := confine (F τ) (hF τ (Finset.mem_insert_self _ _)) I1 J1
      hs1.2.2.1 hs1.2.2.2.1 (fun i hi j hj => hr τ (Finset.mem_insert_self _ _) i (hs1.1 hi) j
        (hs1.2.1 hj)) hw K hK
    refine ⟨I2, J2, ?_, Function.update m τ m', fun σ hσ i hi j hj => ?_⟩
    · rw [Finset.card_insert_of_notMem hτ, pow_succ]; exact hs1.trans hs2
    · rw [Finset.mem_insert] at hσ
      rcases hσ with h | h
      · subst h; simp only [Function.update_self]; exact hm' i hi j hj
      · have hne : σ ≠ τ := fun h' => hτ (h' ▸ h)
        simp only [Function.update_of_ne hne]
        exact hm σ h i (hs2.1 hi) j (hs2.2.1 hj)

end Erdos1088
