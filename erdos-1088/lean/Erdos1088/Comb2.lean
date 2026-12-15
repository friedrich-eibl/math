import Erdos1088.Comb1

/-!
# Section 4: an abundance of choices between two sets
-/

open Finset

namespace Erdos1088

/-- number of frequent labels required -/
def Qn (n : ℕ) : ℕ := 3 * n ^ 2
/-- number of types in a cover -/
def Kn (n : ℕ) : ℕ := 6 * n ^ 2
/-- rank bound for the product matrix -/
def Pk (R n : ℕ) : ℕ := (R + 1) ^ Kn n
/-- the frequency threshold `1/η` -/
def N0 (R n G : ℕ) : ℕ := 8 * Pk R n * (G + n ^ 2 + 1)
/-- the size parameter `M` -/
def Mj (R n G : ℕ) : ℕ := 4 * n ^ 2 * N0 R n G

lemma Pk_pos (R n : ℕ) : 0 < Pk R n := by unfold Pk; positivity
lemma N0_pos (R n G : ℕ) : 0 < N0 R n G := by unfold N0; have := Pk_pos R n; positivity

variable {P : Type*} [DecidableEq P]

/-- the frequent labels from `c` into `B` -/
noncomputable def Fr (D : P → P → ℝ) (c : P) (B : Finset P) (N : ℕ) : Finset ℝ :=
  (B.image (D c)).filter (fun t => B.card ≤ N * (B.filter (fun x => D c x = t)).card)

/-- the forbidden-rectangle property -/
def FR (D : P → P → ℝ) (X : Finset P) (K Λ : ℕ) : Prop :=
  ∀ U ⊆ X, ∀ V ⊆ X, ∀ T : Finset (Ty P P), T.card ≤ K → Covers D T U V →
    U.card ≤ Λ ∨ V.card ≤ Λ

/-- the induction assertion of Section 4 -/
def Assert (D : P → P → ℝ) (X : Finset P) (Λ j G : ℕ) : Prop :=
  ∀ (S W : Finset P) (b : ℕ), S ⊆ X → S.card = j → Rb D S → W ⊆ X → Disjoint W S →
    (∀ x ∈ W, Rb D (insert x S)) → (∀ s ∈ S, ∀ t, (W.filter (fun x => D s x = t)).card ≤ b) →
    Λ ≤ b → 1 ≤ b → W.card ≤ G * b

set_option maxHeartbeats 3200000 in
/-- **Choices between two sets.** -/
theorem choices (D : P → P → ℝ) (hsym : ∀ x y, D x y = D y x) (R : ℕ) (hD : RankLE D R)
    (X : Finset P) (n Λ : ℕ) (hFR : FR D X (Kn n) Λ) (j G : ℕ) (hA : Assert D X Λ (j + 1) G)
    (hjn : j < n) (S W : Finset P) (b : ℕ) (hSX : S ⊆ X) (hSc : S.card = j)
    (hWX : W ⊆ X) (hWS : Disjoint W S) (hW : ∀ x ∈ W, Rb D (insert x S))
    (hmult : ∀ s ∈ S, ∀ t, (W.filter (fun x => D s x = t)).card ≤ b) (hΛb : Λ ≤ b) (hb1 : 1 ≤ b)
    (A B : Finset P) (hAW : A ⊆ W) (hBW : B ⊆ W) (hAB : Disjoint A B)
    (hB : Mj R n G * b ≤ B.card) :
    (A.filter (fun c => (Fr D c B (N0 R n G)).card < Qn n)).card ≤ Λ := by
  classical
  set N := N0 R n G with hN
  have hNpos : 0 < N := N0_pos R n G
  set Ex := A.filter (fun c => (Fr D c B N).card < Qn n) with hEx
  -- the covering types
  let fl : P → List ℝ := fun c => (Fr D c B N).sort (· ≤ ·)
  set T : Finset (Ty P P) :=
    ((range (Qn n)).image (fun l => (Sum.inl (fun c => (fl c).getD l 0) : Ty P P))) ∪
    ((Lab D S).image (fun t => (Sum.inl (fun _ => t) : Ty P P))) ∪
    (S.image (fun s => (Sum.inl (fun c => D c s) : Ty P P))) ∪
    (S.image (fun s => (Sum.inr (fun x => D x s) : Ty P P))) with hT
  have hTcard : T.card ≤ Kn n := by
    have h1 : T.card ≤ Qn n + j ^ 2 + j + j := by
      refine (Finset.card_union_le _ _).trans ?_
      refine add_le_add ((Finset.card_union_le _ _).trans ?_) (Finset.card_image_le.trans hSc.le)
      refine add_le_add ((Finset.card_union_le _ _).trans ?_) (Finset.card_image_le.trans hSc.le)
      refine add_le_add (Finset.card_image_le.trans (by simp)) (Finset.card_image_le.trans ?_)
      rw [← hSc]; exact Lab_card_le S
    have : j ^ 2 + j + j ≤ 3 * n ^ 2 := by nlinarith
    unfold Kn; unfold Qn at h1; omega
  -- coverage criteria
  have covFr : ∀ c ∈ Ex, ∀ x, D c x ∈ Fr D c B N → ∃ τ ∈ T, D c x = ev τ c x := by
    intro c hc x hx
    have hmem : D c x ∈ fl c := by simp [fl, hx]
    obtain ⟨l, hl, hle⟩ := List.mem_iff_getElem.1 hmem
    have hlen : (fl c).length = (Fr D c B N).card := by simp [fl]
    have hcQ := (Finset.mem_filter.1 hc).2
    refine ⟨Sum.inl (fun c => (fl c).getD l 0), ?_, ?_⟩
    · simp only [hT, Finset.mem_union, Finset.mem_image, Finset.mem_range]
      left; left; left; exact ⟨l, by omega, rfl⟩
    · simp only [ev_inl]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some, hle]
  have covLab : ∀ c x, D c x ∈ Lab D S → ∃ τ ∈ T, D c x = ev τ c x := by
    intro c x hx
    refine ⟨Sum.inl (fun _ => D c x), ?_, rfl⟩
    simp only [hT, Finset.mem_union, Finset.mem_image]
    left; left; right; exact ⟨D c x, hx, rfl⟩
  have covRow : ∀ c x, ∀ s ∈ S, D c x = D c s → ∃ τ ∈ T, D c x = ev τ c x := by
    intro c x s hs he
    refine ⟨Sum.inl (fun c => D c s), ?_, he⟩
    simp only [hT, Finset.mem_union, Finset.mem_image]
    left; right; exact ⟨s, hs, rfl⟩
  have covCol : ∀ c x, ∀ s ∈ S, D c x = D x s → ∃ τ ∈ T, D c x = ev τ c x := by
    intro c x s hs he
    refine ⟨Sum.inr (fun x => D x s), ?_, he⟩
    simp only [hT, Finset.mem_union, Finset.mem_image]
    right; exact ⟨s, hs, rfl⟩
  -- the product matrix
  set Fm : P → P → ℝ := fun c x => ∏ τ ∈ T, (D c x - ev τ c x) with hFm
  have hFmrank : RankLE Fm (Pk R n) := by
    have := rankLE_prod_finset T (fun τ c x => D c x - ev τ c x) (R + 1)
      (fun τ _ => (hD.sub (rankLE_ev τ)))
    exact this.mono (Nat.pow_le_pow_right (by omega) hTcard)
  have hFm0 : ∀ c x, Fm c x = 0 ↔ ∃ τ ∈ T, D c x = ev τ c x := by
    intro c x
    simp only [hFm, Finset.prod_eq_zero_iff, sub_eq_zero]
  -- numerics
  set u := B.card / N with hu
  have hNu : N * u ≤ B.card := Nat.mul_div_le B.card N
  have hub : 4 * n ^ 2 * b ≤ u := by
    rw [hu, Nat.le_div_iff_mul_le hNpos]
    have : Mj R n G * b = 4 * n ^ 2 * b * N := by simp only [Mj, hN]; ring
    omega
  have hn1 : 1 ≤ n := by omega
  have hn4 : 1 ≤ 4 * n ^ 2 := by nlinarith
  have hbu : b ≤ u := le_trans (by nlinarith) hub
  set U0 := G * (u + 1) + n ^ 2 * b with hU0
  -- uncovered entries in an exceptional row
  have hrow : ∀ c ∈ Ex, (B.filter (fun x => Fm c x ≠ 0)).card ≤ U0 := by
    intro c hc
    have hcA : c ∈ A := (Finset.mem_filter.1 hc).1
    have hcW : c ∈ W := hAW hcA
    have hcS : c ∉ S := Finset.disjoint_left.1 hWS hcW
    set Coll := B.filter (fun x => ∃ s ∈ S, ∃ s' ∈ S, D s x = D c s') with hColl
    have hCollc : Coll.card ≤ n ^ 2 * b := by
      have hsub : Coll ⊆ S.biUnion (fun s => S.biUnion
          (fun s' => W.filter (fun x => D s x = D c s'))) := by
        intro x hx
        obtain ⟨hxB, s, hs, s', hs', he⟩ := Finset.mem_filter.1 hx
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨s, hs, s', hs', hBW hxB, he⟩
      refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
      calc ∑ s ∈ S, (S.biUnion (fun s' => W.filter (fun x => D s x = D c s'))).card
          ≤ ∑ _s ∈ S, j * b := Finset.sum_le_sum fun s hs =>
            (Finset.card_biUnion_le).trans ((Finset.sum_le_sum fun s' _ =>
              hmult s hs (D c s')).trans (by rw [Finset.sum_const, hSc, smul_eq_mul]))
        _ = j * (j * b) := by rw [Finset.sum_const, hSc, smul_eq_mul]
        _ ≤ n ^ 2 * b := by
            rw [← mul_assoc, sq]
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hjn.le hjn.le)
    set W' := (B.filter (fun x => Fm c x ≠ 0)).filter (fun x => x ∉ Coll) with hW'
    have hxW' : ∀ x ∈ W', x ∈ B ∧ Fm c x ≠ 0 ∧ x ∉ Coll := by
      intro x hx
      simp only [hW', Finset.mem_filter] at hx
      exact ⟨hx.1.1, hx.1.2, hx.2⟩
    have hb' : b ≤ u := hbu
    have hW'bound := hA (insert c S) W' (u + 1) (Finset.insert_subset (hWX hcW) hSX)
      (by rw [Finset.card_insert_of_notMem hcS, hSc]) (hW c hcW)
      (fun x hx => hWX (hBW (hxW' x hx).1))
      (by
        rw [Finset.disjoint_left]
        intro x hx hx'
        obtain ⟨hxB, -, -⟩ := hxW' x hx
        rw [Finset.mem_insert] at hx'
        rcases hx' with rfl | hx'
        · exact Finset.disjoint_left.1 hAB hcA hxB
        · exact Finset.disjoint_left.1 hWS (hBW hxB) hx')
      (by
        intro x hx
        obtain ⟨hxB, hFx, hxC⟩ := hxW' x hx
        have hxW := hBW hxB
        have hxS : x ∉ S := Finset.disjoint_left.1 hWS hxW
        have hxc : x ≠ c := fun h => Finset.disjoint_left.1 hAB hcA (h ▸ hxB)
        have hunc : ¬ ∃ τ ∈ T, D c x = ev τ c x := fun h => hFx ((hFm0 c x).2 h)
        apply rb_insert hsym (by rw [Finset.mem_insert]; push_neg; exact ⟨hxc, hxS⟩) (hW c hcW)
        · intro u1 hu1 u2 hu2 he
          rw [Finset.mem_insert] at hu1 hu2
          rcases hu1 with rfl | hu1 <;> rcases hu2 with rfl | hu2
          · rfl
          · exact absurd (covCol _ x u2 hu2 ((hsym _ _).trans he)) hunc
          · exact absurd (covCol _ x u1 hu1 ((hsym _ _).trans he.symm)) hunc
          · exact rb_insert_inj hxS (hW x hxW) u1 hu1 u2 hu2 he
        · intro u1 hu1 hlab
          rcases mem_Lab_insert hsym hlab with h | ⟨u2, hu2, he⟩
          · rw [Finset.mem_insert] at hu1
            rcases hu1 with rfl | hu1
            · exact hunc (covLab _ x (by rw [hsym]; exact h))
            · exact rb_insert_new hsym hxS (hW x hxW) u1 hu1 h
          · rw [Finset.mem_insert] at hu1
            rcases hu1 with rfl | hu1
            · exact hunc (covRow _ x u2 hu2 (by rw [he, hsym]))
            · exact hxC (Finset.mem_filter.2 ⟨hxB, u1, hu1, u2, hu2, by rw [hsym, he]⟩))
      (by
        intro s hs t
        rw [Finset.mem_insert] at hs
        rcases hs with rfl | hs
        · by_cases ht : t ∈ Fr D s B N
          · have : W'.filter (fun x => D s x = t) = ∅ := by
              apply Finset.eq_empty_of_forall_notMem
              intro x hx
              rw [Finset.mem_filter] at hx
              obtain ⟨-, hFx, -⟩ := hxW' x hx.1
              exact hFx ((hFm0 s x).2 (covFr s hc x (hx.2 ▸ ht)))
            rw [this]; simp
          · have hsub : W'.filter (fun x => D s x = t) ⊆ B.filter (fun x => D s x = t) :=
              Finset.filter_subset_filter _ (fun x hx => (hxW' x hx).1)
            refine (Finset.card_le_card hsub).trans ?_
            by_cases h0 : (B.filter (fun x => D s x = t)).card = 0
            · rw [h0]; omega
            · have hne : t ∈ B.image (D s) := by
                obtain ⟨x, hx⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero h0)
                rw [Finset.mem_filter] at hx
                exact Finset.mem_image.2 ⟨x, hx.1, hx.2⟩
              have : ¬ B.card ≤ N * (B.filter (fun x => D s x = t)).card := fun h =>
                ht (Finset.mem_filter.2 ⟨hne, h⟩)
              have : (B.filter (fun x => D s x = t)).card ≤ u := by
                rw [hu, Nat.le_div_iff_mul_le hNpos]; push_neg at this; linarith
              omega
        · refine (Finset.card_le_card (Finset.filter_subset_filter _ ?_)).trans
            ((hmult s hs t).trans (by omega))
          intro x hx; exact hBW (hxW' x hx).1)
      (by omega) (by omega)
    have hsub : B.filter (fun x => Fm c x ≠ 0) ⊆ W' ∪ Coll := by
      intro x hx
      rw [Finset.mem_union]
      by_cases hxC : x ∈ Coll
      · exact Or.inr hxC
      · left; simp only [hW', Finset.mem_filter]; exact ⟨Finset.mem_filter.1 hx, hxC⟩
    calc (B.filter (fun x => Fm c x ≠ 0)).card ≤ (W' ∪ Coll).card := Finset.card_le_card hsub
      _ ≤ W'.card + Coll.card := Finset.card_union_le _ _
      _ ≤ G * (u + 1) + n ^ 2 * b := add_le_add hW'bound hCollc
  -- a row basis
  obtain ⟨Rw, hRw, hRwc, hsupp⟩ := row_support Fm (Pk R n) hFmrank Ex
  set B'' := B.filter (fun x => ∀ r ∈ Rw, Fm r x = 0) with hB''
  have hcovB : Covers D T Ex B'' := by
    intro c hc x hx
    rw [hB'', Finset.mem_filter] at hx
    exact (hFm0 c x).1 (hsupp c hc x hx.2)
  have hrest : (B.filter (fun x => ¬ ∀ r ∈ Rw, Fm r x = 0)).card ≤ Pk R n * U0 := by
    have hsub : B.filter (fun x => ¬ ∀ r ∈ Rw, Fm r x = 0) ⊆
        Rw.biUnion (fun r => B.filter (fun x => Fm r x ≠ 0)) := by
      intro x hx
      rw [Finset.mem_filter] at hx
      push_neg at hx
      obtain ⟨r, hr, hFr⟩ := hx.2
      exact Finset.mem_biUnion.2 ⟨r, hr, Finset.mem_filter.2 ⟨hx.1, hFr⟩⟩
    refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
    calc ∑ r ∈ Rw, (B.filter (fun x => Fm r x ≠ 0)).card ≤ ∑ _r ∈ Rw, U0 :=
          Finset.sum_le_sum fun r hr => hrow r (hRw hr)
      _ = Rw.card * U0 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ Pk R n * U0 := Nat.mul_le_mul_right _ hRwc
  have hsplit := Finset.card_filter_add_card_filter_not (s := B) (fun x => ∀ r ∈ Rw, Fm r x = 0)
  have hkey : 4 * (Pk R n * U0) ≤ B.card := by
    have hu1 : 1 ≤ u := le_trans (Nat.mul_pos (by omega) hb1) hub
    have e1 : 4 * (Pk R n * U0) ≤ 8 * Pk R n * G * u + 4 * Pk R n * n ^ 2 * u := by
      rw [hU0]
      have h1 : G * (u + 1) ≤ G * (2 * u) := Nat.mul_le_mul_left _ (by omega)
      have h2 : n ^ 2 * b ≤ n ^ 2 * u := Nat.mul_le_mul_left _ hbu
      have h3 := Nat.mul_le_mul_left (4 * Pk R n) (add_le_add h1 h2)
      calc 4 * (Pk R n * (G * (u + 1) + n ^ 2 * b)) =
          4 * Pk R n * (G * (u + 1) + n ^ 2 * b) := by ring
        _ ≤ 4 * Pk R n * (G * (2 * u) + n ^ 2 * u) := h3
        _ = 8 * Pk R n * G * u + 4 * Pk R n * n ^ 2 * u := by ring
    have e2 : N * u = 8 * Pk R n * G * u + 8 * Pk R n * n ^ 2 * u + 8 * Pk R n * u := by
      simp only [hN, N0]; ring
    have e3 : 4 * Pk R n * n ^ 2 * u ≤ 8 * Pk R n * n ^ 2 * u :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num)))
    calc 4 * (Pk R n * U0) ≤ 8 * Pk R n * G * u + 4 * Pk R n * n ^ 2 * u := e1
      _ ≤ 8 * Pk R n * G * u + 8 * Pk R n * n ^ 2 * u := Nat.add_le_add_left e3 _
      _ ≤ N * u := by rw [e2]; exact Nat.le_add_right _ _
      _ ≤ B.card := hNu
  have hBlarge : 4 * Λ < 3 * B.card := by
    have h0 : 4 * (n ^ 2 * b * N) ≤ B.card := by
      have : Mj R n G * b = 4 * (n ^ 2 * b * N) := by simp only [Mj, hN]; ring
      omega
    have h1 : b ≤ n ^ 2 * b * N := by
      have : 1 ≤ n ^ 2 * N := Nat.mul_pos (by positivity) hNpos
      calc b = 1 * b := by ring
        _ ≤ (n ^ 2 * N) * b := Nat.mul_le_mul_right _ this
        _ = n ^ 2 * b * N := by ring
    omega
  rcases hFR Ex ((Finset.filter_subset _ _).trans (hAW.trans hWX)) B''
    ((Finset.filter_subset _ _).trans (hBW.trans hWX)) T hTcard hcovB with h | h
  · exact h
  · exfalso
    have : B''.card + (B.filter (fun x => ¬ ∀ r ∈ Rw, Fm r x = 0)).card = B.card := hsplit
    generalize Pk R n * U0 = Z at hrest hkey
    omega

end Erdos1088
