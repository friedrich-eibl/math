import Erdos1088.Lemma2d

/-!
# Theorem 3, part 1: subrectangles, comparisons and tournaments

`Sub I J c I' J'` says that `I' × J'` is a nonempty subrectangle of `I × J` retaining at least
a `1/c` fraction of each side.
-/

open Finset

namespace Erdos1088

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- a nonempty subrectangle retaining a `1/c` fraction of each side -/
def Sub (I : Finset α) (J : Finset β) (c : ℕ) (I' : Finset α) (J' : Finset β) : Prop :=
  I' ⊆ I ∧ J' ⊆ J ∧ I'.Nonempty ∧ J'.Nonempty ∧ I.card ≤ c * I'.card ∧ J.card ≤ c * J'.card

lemma Sub.refl {I : Finset α} {J : Finset β} (hI : I.Nonempty) (hJ : J.Nonempty) :
    Sub I J 1 I J := ⟨le_rfl, le_rfl, hI, hJ, by simp, by simp⟩

lemma Sub.trans {I I' I'' : Finset α} {J J' J'' : Finset β} {c c' : ℕ}
    (h : Sub I J c I' J') (h' : Sub I' J' c' I'' J'') : Sub I J (c * c') I'' J'' := by
  obtain ⟨h1, h2, -, -, h5, h6⟩ := h
  obtain ⟨h1', h2', h3', h4', h5', h6'⟩ := h'
  refine ⟨h1'.trans h1, h2'.trans h2, h3', h4', ?_, ?_⟩
  · calc I.card ≤ c * I'.card := h5
      _ ≤ c * (c' * I''.card) := Nat.mul_le_mul_left _ h5'
      _ = c * c' * I''.card := by ring
  · calc J.card ≤ c * J'.card := h6
      _ ≤ c * (c' * J''.card) := Nat.mul_le_mul_left _ h6'
      _ = c * c' * J''.card := by ring

lemma Sub.mono {I I' : Finset α} {J J' : Finset β} {c c' : ℕ} (h : Sub I J c I' J')
    (hc : c ≤ c') : Sub I J c' I' J' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h1, h2, h3, h4, h5.trans (Nat.mul_le_mul_right _ hc),
    h6.trans (Nat.mul_le_mul_right _ hc)⟩

/-- shrinking only the rows -/
lemma Sub.rows {I I' : Finset α} {J : Finset β} {c : ℕ} (h1 : I' ⊆ I) (h3 : I'.Nonempty)
    (hJ : J.Nonempty) (h5 : I.card ≤ c * I'.card) (hc : 1 ≤ c) : Sub I J c I' J :=
  ⟨h1, le_rfl, h3, hJ, h5, by nlinarith⟩

/-- shrinking only the columns -/
lemma Sub.cols {I : Finset α} {J J' : Finset β} {c : ℕ} (h2 : J' ⊆ J) (h4 : J'.Nonempty)
    (hI : I.Nonempty) (h6 : J.card ≤ c * J'.card) (hc : 1 ≤ c) : Sub I J c I J' :=
  ⟨le_rfl, h2, hI, h4, by nlinarith, h6⟩

lemma Sub.ne_left {I I' : Finset α} {J J' : Finset β} {c : ℕ} (h : Sub I J c I' J') :
    I.Nonempty := h.2.2.1.mono h.1

lemma Sub.ne_right {I I' : Finset α} {J J' : Finset β} {c : ℕ} (h : Sub I J c I' J') :
    J.Nonempty := h.2.2.2.1.mono h.2.1

lemma nonempty_of_card_le {γ : Type*} {S S' : Finset γ} {c : ℕ} (hS : S.Nonempty)
    (h : S.card ≤ c * S'.card) : S'.Nonempty := by
  rw [← Finset.card_pos]
  have := Finset.card_pos.2 hS
  by_contra h0
  push_neg at h0
  have : S'.card = 0 := by omega
  rw [this, mul_zero] at h
  omega

/-- one of two complementary parts has at least half the elements -/
lemma half_split {γ : Type*} (S : Finset γ) (p : γ → Prop) [DecidablePred p] :
    S.card ≤ 2 * (S.filter p).card ∨ S.card ≤ 2 * (S.filter (fun x => ¬ p x)).card := by
  have := Finset.card_filter_add_card_filter_not (s := S) p
  omega

/-- pigeonhole with the largest fiber -/
lemma pigeon {γ δ : Type*} [DecidableEq δ] (s : Finset γ) (t : Finset δ) (f : γ → δ)
    (hf : ∀ x ∈ s, f x ∈ t) (hs : s.Nonempty) :
    ∃ y ∈ t, s.card ≤ t.card * (s.filter (fun x => f x = y)).card ∧
      (s.filter (fun x => f x = y)).Nonempty := by
  have ht : t.Nonempty := ⟨f hs.choose, hf _ hs.choose_spec⟩
  obtain ⟨y, hy, hmax⟩ := t.exists_max_image (fun y => (s.filter (fun x => f x = y)).card) ht
  have hle : s.card ≤ t.card * (s.filter (fun x => f x = y)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := t) (fun x hx => hf x hx)]
    calc ∑ b ∈ t, (s.filter (fun x => f x = b)).card ≤
        ∑ _b ∈ t, (s.filter (fun x => f x = y)).card := Finset.sum_le_sum fun b hb => hmax b hb
      _ = t.card * (s.filter (fun x => f x = y)).card := by rw [Finset.sum_const, smul_eq_mul]
  exact ⟨y, hy, hle, nonempty_of_card_le hs hle⟩

/-- median -/
lemma median {γ : Type*} (S : Finset γ) (f : γ → ℝ) (hS : S.Nonempty) :
    ∃ m : ℝ, S.card ≤ 2 * (S.filter (fun i => f i ≤ m)).card ∧
      S.card ≤ 2 * (S.filter (fun i => m ≤ f i)).card := by
  classical
  set V := S.image f
  set C := V.filter (fun v => S.card ≤ 2 * (S.filter (fun i => f i ≤ v)).card)
  have hV : V.Nonempty := hS.image f
  have hC : C.Nonempty := by
    refine ⟨V.max' hV, Finset.mem_filter.2 ⟨V.max'_mem hV, ?_⟩⟩
    have : S.filter (fun i => f i ≤ V.max' hV) = S := by
      apply Finset.filter_true_of_mem
      intro i hi
      exact V.le_max' _ (Finset.mem_image_of_mem f hi)
    rw [this]; omega
  set m := C.min' hC
  have hmC := C.min'_mem hC
  rw [Finset.mem_filter] at hmC
  refine ⟨m, hmC.2, ?_⟩
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun i => m ≤ f i)
  by_cases hlt : (S.filter (fun i => ¬ m ≤ f i)).Nonempty
  · set L := S.filter (fun i => ¬ m ≤ f i)
    set m' := (L.image f).max' (hlt.image f)
    have hm'L := (L.image f).max'_mem (hlt.image f)
    rw [Finset.mem_image] at hm'L
    obtain ⟨i0, hi0, hfi0'⟩ := hm'L
    have hfi0 : f i0 = m' := hfi0'
    have hi0' := Finset.mem_filter.1 hi0
    have hm'lt : m' < m := by rw [← hfi0]; push_neg at hi0'; exact hi0'.2
    have heq : S.filter (fun i => f i ≤ m') = L := by
      ext i
      simp only [L, Finset.mem_filter, not_le]
      constructor
      · rintro ⟨hi, h⟩; exact ⟨hi, lt_of_le_of_lt h hm'lt⟩
      · rintro ⟨hi, h⟩
        exact ⟨hi, (L.image f).le_max' _ (Finset.mem_image_of_mem f
          (Finset.mem_filter.2 ⟨hi, not_le.2 h⟩))⟩
    have hnot : m' ∉ C := by
      intro hm'C
      have := C.min'_le _ hm'C
      linarith
    have hm'V : m' ∈ V := by rw [← hfi0]; exact Finset.mem_image_of_mem f hi0'.1
    have : ¬ S.card ≤ 2 * (S.filter (fun i => f i ≤ m')).card := by
      intro h; exact hnot (Finset.mem_filter.2 ⟨hm'V, h⟩)
    rw [heq] at this
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hlt
    rw [hlt, Finset.card_empty] at hsplit
    omega

/-- comparison of a row function with a column function -/
lemma cmp_rc (f : α → ℝ) (g : β → ℝ) (I : Finset α) (J : Finset β) (hI : I.Nonempty)
    (hJ : J.Nonempty) : ∃ I' J', Sub I J 2 I' J' ∧
      ((∀ i ∈ I', ∀ j ∈ J', f i ≤ g j) ∨ (∀ i ∈ I', ∀ j ∈ J', g j ≤ f i)) := by
  obtain ⟨m, hm1, hm2⟩ := median I f hI
  rcases half_split J (fun j => g j ≤ m) with h | h
  · refine ⟨I.filter (fun i => m ≤ f i), J.filter (fun j => g j ≤ m),
      ⟨Finset.filter_subset _ _, Finset.filter_subset _ _, nonempty_of_card_le hI hm2,
        nonempty_of_card_le hJ h, hm2, h⟩, Or.inr ?_⟩
    intro i hi j hj
    rw [Finset.mem_filter] at hi hj
    linarith [hi.2, hj.2]
  · refine ⟨I.filter (fun i => f i ≤ m), J.filter (fun j => ¬ g j ≤ m),
      ⟨Finset.filter_subset _ _, Finset.filter_subset _ _, nonempty_of_card_le hI hm1,
        nonempty_of_card_le hJ h, hm1, h⟩, Or.inl ?_⟩
    intro i hi j hj
    rw [Finset.mem_filter] at hi hj
    push_neg at hj
    linarith [hi.2, hj.2]

/-- comparison of two types -/
lemma cmp_ty (u v : Ty α β) (I : Finset α) (J : Finset β) (hI : I.Nonempty)
    (hJ : J.Nonempty) : ∃ I' J', Sub I J 2 I' J' ∧
      ((∀ i ∈ I', ∀ j ∈ J', ev u i j ≤ ev v i j) ∨ (∀ i ∈ I', ∀ j ∈ J', ev v i j ≤ ev u i j)) := by
  rcases u with f | f <;> rcases v with g | g
  · rcases half_split I (fun i => f i ≤ g i) with h | h
    · refine ⟨_, J, Sub.rows (Finset.filter_subset _ _) (nonempty_of_card_le hI h) hJ h
        (by norm_num), Or.inl ?_⟩
      intro i hi j _; rw [Finset.mem_filter] at hi; simpa using hi.2
    · refine ⟨_, J, Sub.rows (Finset.filter_subset _ _) (nonempty_of_card_le hI h) hJ h
        (by norm_num), Or.inr ?_⟩
      intro i hi j _; rw [Finset.mem_filter] at hi; simp only [ev_inl]; push_neg at hi
      exact hi.2.le
  · obtain ⟨I', J', hs, h⟩ := cmp_rc f g I J hI hJ
    exact ⟨I', J', hs, by simpa using h⟩
  · obtain ⟨I', J', hs, h⟩ := cmp_rc g f I J hI hJ
    exact ⟨I', J', hs, by simpa using h.symm⟩
  · rcases half_split J (fun j => f j ≤ g j) with h | h
    · refine ⟨I, _, Sub.cols (Finset.filter_subset _ _) (nonempty_of_card_le hJ h) hI h
        (by norm_num), Or.inl ?_⟩
      intro i _ j hj; rw [Finset.mem_filter] at hj; simpa using hj.2
    · refine ⟨I, _, Sub.cols (Finset.filter_subset _ _) (nonempty_of_card_le hJ h) hI h
        (by norm_num), Or.inr ?_⟩
      intro i _ j hj; rw [Finset.mem_filter] at hj; simp only [ev_inr]; push_neg at hj
      exact hj.2.le

/-- tournament for a minimum type -/
lemma tournament (T : Finset (Ty α β)) (hT : T.Nonempty) (I : Finset α) (J : Finset β)
    (hI : I.Nonempty) (hJ : J.Nonempty) :
    ∃ I' J', Sub I J (2 ^ T.card) I' J' ∧
      ∃ a ∈ T, ∀ τ ∈ T, ∀ i ∈ I', ∀ j ∈ J', ev a i j ≤ ev τ i j := by
  classical
  induction T using Finset.induction_on generalizing I J with
  | empty => exact absurd hT (by simp)
  | @insert τ T hτ ih =>
    rw [Finset.card_insert_of_notMem hτ]
    rcases T.eq_empty_or_nonempty with h0 | hne
    · subst h0
      refine ⟨I, J, (Sub.refl hI hJ).mono (by simp), τ, by simp, ?_⟩
      intro σ hσ i _ j _
      rw [Finset.mem_insert] at hσ
      rcases hσ with h | h
      · rw [h]
      · simp at h
    obtain ⟨I1, J1, hs1, a, ha, hmin⟩ := ih hne I J hI hJ
    obtain ⟨I2, J2, hs2, hcmp⟩ := cmp_ty a τ I1 J1 hs1.2.2.1 hs1.2.2.2.1
    have hsub := hs1.trans hs2
    rw [← pow_succ] at hsub
    rcases hcmp with h | h
    · refine ⟨I2, J2, hsub, a, Finset.mem_insert_of_mem ha, ?_⟩
      intro σ hσ i hi j hj
      rw [Finset.mem_insert] at hσ
      rcases hσ with h' | h'
      · rw [h']; exact h i hi j hj
      · exact hmin σ h' i (hs2.1 hi) j (hs2.2.1 hj)
    · refine ⟨I2, J2, hsub, τ, Finset.mem_insert_self _ _, ?_⟩
      intro σ hσ i hi j hj
      rw [Finset.mem_insert] at hσ
      rcases hσ with h' | h'
      · rw [h']
      · exact (h i hi j hj).trans (hmin σ h' i (hs2.1 hi) j (hs2.2.1 hj))

/-- negation of a type -/
def Ty.neg : Ty α β → Ty α β
  | Sum.inl f => Sum.inl (fun i => - f i)
  | Sum.inr g => Sum.inr (fun j => - g j)

@[simp] lemma ev_neg (t : Ty α β) (i : α) (j : β) : ev (Ty.neg t) i j = - ev t i j := by
  rcases t with f | g <;> rfl

/-- tournament for a maximum type -/
lemma tournament_max (T : Finset (Ty α β)) (hT : T.Nonempty) (I : Finset α) (J : Finset β)
    (hI : I.Nonempty) (hJ : J.Nonempty) :
    ∃ I' J', Sub I J (2 ^ T.card) I' J' ∧
      ∃ b ∈ T, ∀ τ ∈ T, ∀ i ∈ I', ∀ j ∈ J', ev τ i j ≤ ev b i j := by
  classical
  obtain ⟨I', J', hs, a, ha, hmin⟩ := tournament (T.image Ty.neg) (hT.image _) I J hI hJ
  rw [Finset.mem_image] at ha
  obtain ⟨b, hb, rfl⟩ := ha
  refine ⟨I', J', hs.mono (Nat.pow_le_pow_right (by norm_num) Finset.card_image_le), b, hb, ?_⟩
  intro τ hτ i hi j hj
  have := hmin (Ty.neg τ) (Finset.mem_image_of_mem _ hτ) i hi j hj
  simp only [ev_neg] at this
  linarith

/-- trimming to a power of two -/
lemma trim {γ : Type*} (S : Finset γ) (hS : S.Nonempty) :
    ∃ S' ⊆ S, S'.card = 2 ^ Nat.log 2 S.card ∧ S.card ≤ 2 * S'.card := by
  have hne : S.card ≠ 0 := (Finset.card_pos.2 hS).ne'
  obtain ⟨S', hS', hc⟩ := Finset.exists_subset_card_eq (Nat.pow_log_le_self 2 hne)
  refine ⟨S', hS', hc, ?_⟩
  rw [hc]
  have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) S.card
  rw [pow_succ] at this
  omega

end Erdos1088
