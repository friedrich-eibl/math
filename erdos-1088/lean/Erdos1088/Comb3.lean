import Erdos1088.Comb2

/-!
# Section 5: choosing the points and closing the induction
-/

open Finset

namespace Erdos1088

/-- distinct representatives avoiding a forbidden set -/
lemma sdr (L : Finset ℕ) (Fq : ℕ → Finset ℝ) (F : Finset ℝ) (Q : ℕ) (hQ : F.card + L.card ≤ Q)
    (hFq : ∀ l ∈ L, Q ≤ (Fq l).card) :
    ∃ t : ℕ → ℝ, (∀ l ∈ L, t l ∈ Fq l ∧ t l ∉ F) ∧ ∀ l ∈ L, ∀ l' ∈ L, t l = t l' → l = l' := by
  classical
  induction L using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp, by simp⟩
  | @insert a L ha ih =>
    rw [Finset.card_insert_of_notMem ha] at hQ
    obtain ⟨t, ht1, ht2⟩ := ih (by omega) (fun l hl => hFq l (Finset.mem_insert_of_mem hl))
    have hlt : (F ∪ L.image t).card < (Fq a).card := by
      have := hFq a (Finset.mem_insert_self _ _)
      have h1 := Finset.card_union_le F (L.image t)
      have h2 : (L.image t).card ≤ L.card := Finset.card_image_le
      omega
    obtain ⟨y, hy, hyF⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    rw [Finset.mem_union, not_or, Finset.mem_image] at hyF
    push_neg at hyF
    refine ⟨Function.update t a y, ?_, ?_⟩
    · intro l hl
      rw [Finset.mem_insert] at hl
      rcases hl with rfl | hl
      · simp only [Function.update_self]; exact ⟨hy, hyF.1⟩
      · have hne : l ≠ a := fun h => ha (h ▸ hl)
        simp only [Function.update_of_ne hne]
        exact ht1 l hl
    · intro l hl l' hl' he
      rw [Finset.mem_insert] at hl hl'
      rcases hl with rfl | hl <;> rcases hl' with rfl | hl'
      · rfl
      · have hne : l' ≠ l := fun h => ha (h ▸ hl')
        simp only [Function.update_self, Function.update_of_ne hne] at he
        exact absurd he.symm (hyF.2 l' hl')
      · have hne : l ≠ l' := fun h => ha (h ▸ hl)
        simp only [Function.update_self, Function.update_of_ne hne] at he
        exact absurd he (hyF.2 l hl)
      · have hne : l ≠ a := fun h => ha (h ▸ hl)
        have hne' : l' ≠ a := fun h => ha (h ▸ hl')
        simp only [Function.update_of_ne hne, Function.update_of_ne hne'] at he
        exact ht2 l hl l' hl' he

/-- splitting off disjoint parts of a prescribed size -/
lemma partition {P : Type*} [DecidableEq P] (N : ℕ) :
    ∀ (m : ℕ) (W : Finset P), m * N ≤ W.card → ∃ B : ℕ → Finset P,
      (∀ l < m, B l ⊆ W ∧ (B l).card = N) ∧ ∀ l < m, ∀ l' < m, l ≠ l' → Disjoint (B l) (B l') := by
  intro m
  induction m with
  | zero => intro W _; exact ⟨fun _ => ∅, by simp, by simp⟩
  | succ m ih =>
    intro W hW
    obtain ⟨B0, hB0, hB0c⟩ := Finset.exists_subset_card_eq (show N ≤ W.card by nlinarith)
    have hW' : m * N ≤ (W \ B0).card := by
      rw [Finset.card_sdiff_of_subset hB0, hB0c]; rw [Nat.succ_mul] at hW; omega
    obtain ⟨B', hB'1, hB'2⟩ := ih (W \ B0) hW'
    refine ⟨fun l => if l < m then B' l else B0, ?_, ?_⟩
    · intro l hl
      by_cases h : l < m
      · simp only [h, if_true]
        exact ⟨(hB'1 l h).1.trans Finset.sdiff_subset, (hB'1 l h).2⟩
      · simp only [h, if_false]; exact ⟨hB0, hB0c⟩
    · intro l hl l' hl' hne
      by_cases h : l < m <;> by_cases h' : l' < m <;> simp only [h, h', if_true, if_false]
      · exact hB'2 l h l' h' hne
      · exact Finset.disjoint_of_subset_left (hB'1 l h).1 Finset.sdiff_disjoint
      · exact Finset.disjoint_of_subset_right (hB'1 l' h').1 Finset.disjoint_sdiff
      · exact absurd (by omega : l = l') hne

variable {P : Type*} [DecidableEq P]

section greedy

variable (D : P → P → ℝ) (hsym : ∀ x y, D x y = D y x) (R : ℕ) (hD : RankLE D R)
  (X : Finset P) (n Λ : ℕ) (hn : 1 ≤ n) (hfree : ∀ U ⊆ X, U.card = n → ¬ Rb D U)
  (hFR : FR D X (Kn n) Λ) (j G : ℕ) (hA : Assert D X Λ (j + 1) G)
  (S W : Finset P) (b : ℕ) (hSX : S ⊆ X) (hSc : S.card = j)
  (hWX : W ⊆ X) (hWS : Disjoint W S) (hW : ∀ x ∈ W, Rb D (insert x S))
  (hmult : ∀ s ∈ S, ∀ t, (W.filter (fun x => D s x = t)).card ≤ b) (hΛb : Λ ≤ b) (hb1 : 1 ≤ b)

/-- the invariant of the greedy selection -/
def Inv (T : Finset P) (L : Finset ℕ) (B : ℕ → Finset P) (ρ : P → ℕ → ℝ) (e : ℕ) : Prop :=
  T ⊆ W ∧ T.card + L.card + j = n ∧ Rb D (S ∪ T) ∧
  (∀ z ∈ T, ∀ l ∈ L, ∀ x ∈ B l, D z x = ρ z l) ∧
  (∀ z ∈ T, ∀ l ∈ L, ∀ z' ∈ T, ∀ l' ∈ L, ρ z l = ρ z' l' → z = z' ∧ l = l') ∧
  (∀ z ∈ T, ∀ l ∈ L, ρ z l ∉ Lab D (S ∪ T)) ∧
  (∀ l ∈ L, B l ⊆ W) ∧
  (∀ l ∈ L, ∀ x ∈ B l, ∀ s ∈ S, D x s ∉ Lab D (S ∪ T) ∧ ∀ z ∈ T, ∀ l' ∈ L, D x s ≠ ρ z l') ∧
  (∀ l ∈ L, ∀ l' ∈ L, l ≠ l' → Disjoint (B l) (B l')) ∧
  (∀ l ∈ L, Disjoint (B l) T) ∧
  (∀ l ∈ L, Mj R n G ^ e * b ≤ (B l).card) ∧
  L.card ≤ e + 1

include hsym hWS hW in
/-- adding a candidate keeps the chosen set rainbow -/
lemma add_rb (T : Finset P) (L : Finset ℕ) (B : ℕ → Finset P) (ρ : P → ℕ → ℝ) (e : ℕ)
    (hI : Inv D R n j G S W b T L B ρ e) (l0 : ℕ) (hl0 : l0 ∈ L) (c : P) (hc : c ∈ B l0) :
    Rb D (insert c (S ∪ T)) ∧ c ∉ S ∪ T := by
  obtain ⟨hTW, -, hrb, hρ, hρinj, hρlab, hBW, hcand, -, hBT, -, -⟩ := hI
  have hcW := hBW l0 hl0 hc
  have hcS : c ∉ S := Finset.disjoint_left.1 hWS hcW
  have hcT : c ∉ T := Finset.disjoint_left.1 (hBT l0 hl0) hc
  have hcST : c ∉ S ∪ T := by rw [Finset.mem_union]; push_neg; exact ⟨hcS, hcT⟩
  refine ⟨rb_insert hsym hcST hrb ?_ ?_, hcST⟩
  · intro u hu u' hu' he
    rw [Finset.mem_union] at hu hu'
    rcases hu with hu | hu <;> rcases hu' with hu' | hu'
    · exact rb_insert_inj hcS (hW c hcW) u hu u' hu' he
    · have := (hcand l0 hl0 c hc u hu).2 u' hu' l0 hl0
      rw [he, hsym, hρ u' hu' l0 hl0 c hc] at this
      exact absurd rfl this
    · have := (hcand l0 hl0 c hc u' hu').2 u hu l0 hl0
      rw [← he, hsym, hρ u hu l0 hl0 c hc] at this
      exact absurd rfl this
    · rw [hsym, hρ u hu l0 hl0 c hc, hsym, hρ u' hu' l0 hl0 c hc] at he
      exact (hρinj u hu l0 hl0 u' hu' l0 hl0 he).1
  · intro u hu
    rw [Finset.mem_union] at hu
    rcases hu with hu | hu
    · exact (hcand l0 hl0 c hc u hu).1
    · rw [hsym, hρ u hu l0 hl0 c hc]; exact hρlab u hu l0 hl0

set_option maxHeartbeats 6400000 in
include hsym hD hn hfree hFR hA hSX hSc hWX hWS hW hmult hΛb hb1 in
/-- **the greedy selection** cannot run to completion -/
theorem greedy : ∀ (m : ℕ) (T : Finset P) (L : Finset ℕ) (B : ℕ → Finset P) (ρ : P → ℕ → ℝ)
    (e : ℕ), L.card = m → 1 ≤ m → Inv D R n j G S W b T L B ρ e → False := by
  classical
  intro m
  induction m with
  | zero => intro T L B ρ e _ h; omega
  | succ m ih =>
    intro T L B ρ e hLc _ hI
    have hI' := hI
    obtain ⟨hTW, hcard, hrb, hρ, hρinj, hρlab, hBW, hcand, hdisj, hBT, hsize, hLe⟩ := hI'
    obtain ⟨l0, hl0⟩ : L.Nonempty := Finset.card_pos.1 (by omega)
    have hM1 : 1 ≤ Mj R n G := by
      unfold Mj; have := N0_pos R n G; have : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ hn
      nlinarith
    have hTS : Disjoint T S := Finset.disjoint_of_subset_left hTW hWS
    have hSTc : (S ∪ T).card = j + T.card := by
      rw [Finset.card_union_of_disjoint hTS.symm, hSc]
    have hSTX : S ∪ T ⊆ X := Finset.union_subset hSX (hTW.trans hWX)
    by_cases hm : m = 0
    · -- the last point completes a rainbow `n`-set
      subst hm
      obtain ⟨c, hc⟩ : (B l0).Nonempty := by
        rw [← Finset.card_pos]
        have := hsize l0 hl0
        have : 1 ≤ Mj R n G ^ e * b := Nat.mul_le_mul (Nat.one_le_pow _ _ hM1) hb1
        omega
      obtain ⟨hrbc, hcST⟩ := add_rb D hsym R n j G S W b hWS hW T L B ρ e hI l0 hl0 c hc
      exact hfree (insert c (S ∪ T)) (Finset.insert_subset (hWX (hBW l0 hl0 hc)) hSTX)
        (by rw [Finset.card_insert_of_notMem hcST, hSTc]; omega) hrbc
    -- at least two sets remain
    set L' := L.erase l0 with hL'
    have hL'c : L'.card = m := by rw [Finset.card_erase_of_mem hl0]; omega
    have he1 : 1 ≤ e := by omega
    set N := N0 R n G
    set M := Mj R n G
    set A := B l0
    have hAW := hBW l0 hl0
    -- sizes
    have hBbig : ∀ l ∈ L, M * b ≤ (B l).card := by
      intro l hl
      refine le_trans ?_ (hsize l hl)
      exact Nat.mul_le_mul_right _ (by
        calc M = M ^ 1 := (pow_one M).symm
          _ ≤ M ^ e := Nat.pow_le_pow_right (by omega) he1)
    -- a non-exceptional candidate
    set Ex := L'.biUnion (fun l => A.filter (fun c => (Fr D c (B l) N).card < Qn n))
    have hExc : Ex.card ≤ L'.card * Λ := by
      refine (Finset.card_biUnion_le).trans ?_
      calc ∑ l ∈ L', (A.filter (fun c => (Fr D c (B l) N).card < Qn n)).card ≤ ∑ _l ∈ L', Λ := by
            refine Finset.sum_le_sum fun l hl => ?_
            have hl' := Finset.mem_of_mem_erase hl
            have hne := Finset.ne_of_mem_erase hl
            exact choices D hsym R hD X n Λ hFR j G hA (by omega) S W b hSX hSc hWX hWS hW hmult
              hΛb hb1 A (B l) hAW (hBW l hl') (hdisj l0 hl0 l hl' hne.symm) (hBbig l hl')
        _ = L'.card * Λ := by rw [Finset.sum_const, smul_eq_mul]
    have hAbig : Ex.card < A.card := by
      have h1 : L'.card * Λ ≤ n * b := Nat.mul_le_mul (by omega) hΛb
      have h2 : n * b < M * b := by
        apply Nat.mul_lt_mul_of_pos_right _ (by omega)
        have : n < 4 * n ^ 2 * N := by
          have := N0_pos R n G
          have : n < 4 * n ^ 2 := by nlinarith
          nlinarith
        simpa [M, Mj] using this
      have : M * b ≤ A.card := hBbig l0 hl0
      omega
    obtain ⟨c, hcA, hcEx⟩ := Finset.exists_mem_notMem_of_card_lt_card hAbig
    have hfreq : ∀ l ∈ L', Qn n ≤ (Fr D c (B l) N).card := by
      intro l hl
      by_contra h
      push_neg at h
      exact hcEx (Finset.mem_biUnion.2 ⟨l, hl, Finset.mem_filter.2 ⟨hcA, h⟩⟩)
    obtain ⟨hrbc, hcST⟩ := add_rb D hsym R n j G S W b hWS hW T L B ρ e hI l0 hl0 c hcA
    have hcW : c ∈ W := hAW hcA
    have hcT : c ∉ T := fun h => hcST (Finset.mem_union_right _ h)
    have hcS : c ∉ S := fun h => hcST (Finset.mem_union_left _ h)
    -- choose the new reserved labels
    set Fb := Lab D (insert c (S ∪ T)) ∪ (T ×ˢ L').image (fun p => ρ p.1 p.2)
    have hFb : Fb.card + L'.card ≤ Qn n := by
      have h1 : (Lab D (insert c (S ∪ T))).card ≤ n ^ 2 := by
        refine (Lab_card_le _).trans (Nat.pow_le_pow_left ?_ 2)
        rw [Finset.card_insert_of_notMem hcST, hSTc]; omega
      have h2 : ((T ×ˢ L').image (fun p => ρ p.1 p.2)).card ≤ n ^ 2 := by
        refine Finset.card_image_le.trans ?_
        rw [Finset.card_product, sq]
        exact Nat.mul_le_mul (by omega) (by omega)
      have h3 : Fb.card ≤ (Lab D (insert c (S ∪ T))).card +
          ((T ×ˢ L').image (fun p => ρ p.1 p.2)).card := Finset.card_union_le _ _
      have h4 : L'.card ≤ n ^ 2 := by nlinarith
      unfold Qn; omega
    obtain ⟨t, ht, htinj⟩ := sdr L' (fun l => Fr D c (B l) N) Fb (Qn n) hFb hfreq
    -- the new state
    set NLb := S.image (D c) ∪ L'.image t
    set B' : ℕ → Finset P := fun l =>
      (B l).filter (fun x => D c x = t l ∧ ∀ s ∈ S, D x s ∉ NLb)
    set ρ' : P → ℕ → ℝ := fun z l => if z = c then t l else ρ z l
    have hB'B : ∀ l, B' l ⊆ B l := fun l => Finset.filter_subset _ _
    have hLab_new : ∀ y, y ∈ Lab D (S ∪ insert c T) →
        y ∈ Lab D (S ∪ T) ∨ (∃ u ∈ S, D c u = y) ∨ ∃ u ∈ T, D c u = y := by
      intro y hy
      rw [Finset.union_insert] at hy
      rcases mem_Lab_insert hsym hy with h | ⟨u, hu, h⟩
      · exact Or.inl h
      · rw [Finset.mem_union] at hu
        rcases hu with hu | hu
        · exact Or.inr (Or.inl ⟨u, hu, h⟩)
        · exact Or.inr (Or.inr ⟨u, hu, h⟩)
    have hLsub : L' ⊆ L := Finset.erase_subset _ _
    have hFbLab : ∀ l ∈ L', t l ∉ Lab D (S ∪ insert c T) := by
      intro l hl h
      rw [Finset.union_insert] at h
      exact (ht l hl).2 (Finset.mem_union_left _ h)
    have hFbρ : ∀ l ∈ L', ∀ z ∈ T, ∀ l' ∈ L', t l ≠ ρ z l' := by
      intro l hl z hz l' hl' h
      exact (ht l hl).2 (Finset.mem_union_right _ (Finset.mem_image.2
        ⟨(z, l'), Finset.mem_product.2 ⟨hz, hl'⟩, h.symm⟩))
    have hInv : Inv D R n j G S W b (insert c T) L' B' ρ' (e - 1) := by
      refine ⟨Finset.insert_subset hcW hTW, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hcT]; omega
      · rw [Finset.union_insert]; exact hrbc
      · intro z hz l hl x hx
        have hx' := Finset.mem_filter.1 hx
        rw [Finset.mem_insert] at hz
        rcases hz with rfl | hz
        · simp only [ρ', if_true]; exact hx'.2.1
        · have hzc : z ≠ c := fun h => hcT (h ▸ hz)
          simp only [ρ', hzc, if_false]
          exact hρ z hz l (hLsub hl) x hx'.1
      · intro z hz l hl z' hz' l' hl' he
        rw [Finset.mem_insert] at hz hz'
        rcases hz with rfl | hz <;> rcases hz' with rfl | hz'
        · simp only [ρ', if_true] at he; exact ⟨rfl, htinj l hl l' hl' he⟩
        · have hzc : z' ≠ z := fun h => hcT (h ▸ hz')
          simp only [ρ', hzc, if_true, if_false] at he
          exact absurd he (hFbρ l hl z' hz' l' hl')
        · have hzc : z ≠ z' := fun h => hcT (h ▸ hz)
          simp only [ρ', hzc, if_true, if_false] at he
          exact absurd he.symm (hFbρ l' hl' z hz l hl)
        · have hzc : z ≠ c := fun h => hcT (h ▸ hz)
          have hzc' : z' ≠ c := fun h => hcT (h ▸ hz')
          simp only [ρ', hzc, hzc', if_false] at he
          exact hρinj z hz l (hLsub hl) z' hz' l' (hLsub hl') he
      · intro z hz l hl hlab
        rw [Finset.mem_insert] at hz
        rcases hz with rfl | hz
        · simp only [ρ', if_true] at hlab; exact hFbLab l hl hlab
        · have hzc : z ≠ c := fun h => hcT (h ▸ hz)
          simp only [ρ', hzc, if_false] at hlab
          rcases hLab_new _ hlab with h | ⟨u, hu, h⟩ | ⟨u, hu, h⟩
          · exact hρlab z hz l (hLsub hl) h
          · exact (hcand l0 hl0 c hcA u hu).2 z hz l (hLsub hl) h
          · rw [hsym, hρ u hu l0 hl0 c hcA] at h
            have := (hρinj u hu l0 hl0 z hz l (hLsub hl) h).2
            exact Finset.ne_of_mem_erase hl this.symm
      · intro l hl; exact (hB'B l).trans (hBW l (hLsub hl))
      · intro l hl x hx s hs
        have hx' := Finset.mem_filter.1 hx
        have hxs := hx'.2.2 s hs
        refine ⟨fun hlab => ?_, fun z hz l' hl' he => ?_⟩
        · rcases hLab_new _ hlab with h | ⟨u, hu, h⟩ | ⟨u, hu, h⟩
          · exact (hcand l (hLsub hl) x hx'.1 s hs).1 h
          · exact hxs (Finset.mem_union_left _ (Finset.mem_image.2 ⟨u, hu, h⟩))
          · rw [hsym, hρ u hu l0 hl0 c hcA] at h
            exact (hcand l (hLsub hl) x hx'.1 s hs).2 u hu l0 hl0 h.symm
        · rw [Finset.mem_insert] at hz
          rcases hz with rfl | hz
          · simp only [ρ', if_true] at he
            exact hxs (Finset.mem_union_right _ (Finset.mem_image.2 ⟨l', hl', he.symm⟩))
          · have hzc : z ≠ c := fun h => hcT (h ▸ hz)
            simp only [ρ', hzc, if_false] at he
            exact (hcand l (hLsub hl) x hx'.1 s hs).2 z hz l' (hLsub hl') he
      · intro l hl l' hl' hne
        exact Finset.disjoint_of_subset_left (hB'B l) (Finset.disjoint_of_subset_right (hB'B l')
          (hdisj l (hLsub hl) l' (hLsub hl') hne))
      · intro l hl
        rw [Finset.disjoint_insert_right]
        refine ⟨fun hc' => ?_, Finset.disjoint_of_subset_left (hB'B l) (hBT l (hLsub hl))⟩
        exact Finset.disjoint_left.1 (hdisj l0 hl0 l (hLsub hl) (Finset.ne_of_mem_erase hl).symm)
          hcA (hB'B l hc')
      · -- the size estimate
        intro l hl
        have hlL := hLsub hl
        set F1 := (B l).filter (fun x => D c x = t l)
        have hF1 : (B l).card ≤ N * F1.card := (Finset.mem_filter.1 (ht l hl).1).2
        set Y := M ^ (e - 1) * b
        have hMe : M ^ e * b = Y * (4 * n ^ 2) * N := by
          simp only [Y, M, Mj]
          rw [show e = (e - 1) + 1 by omega, pow_succ]; simp only [Nat.add_sub_cancel]; ring
        have hF1Y : Y * (4 * n ^ 2) ≤ F1.card := by
          have := (hsize l hlL).trans hF1
          rw [hMe] at this
          have hN := N0_pos R n G
          nlinarith
        set bad := (B l).filter (fun x => ∃ s ∈ S, D x s ∈ NLb)
        have hNLb : NLb.card ≤ n := by
          refine (Finset.card_union_le _ _).trans ?_
          have := Finset.card_image_le (s := S) (f := D c)
          have := Finset.card_image_le (s := L') (f := t)
          omega
        have hbad : bad.card ≤ n ^ 2 * b := by
          have hsub : bad ⊆ S.biUnion (fun s => NLb.biUnion
              (fun y => W.filter (fun x => D s x = y))) := by
            intro x hx
            obtain ⟨hxB, s, hs, hy⟩ := Finset.mem_filter.1 hx
            simp only [Finset.mem_biUnion, Finset.mem_filter]
            exact ⟨s, hs, D x s, hy, hBW l hlL hxB, hsym _ _⟩
          refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
          calc ∑ s ∈ S, (NLb.biUnion (fun y => W.filter (fun x => D s x = y))).card
              ≤ ∑ _s ∈ S, n * b := Finset.sum_le_sum fun s hs =>
                (Finset.card_biUnion_le).trans ((Finset.sum_le_sum fun y _ => hmult s hs y).trans
                  (by rw [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hNLb))
            _ = j * (n * b) := by rw [Finset.sum_const, hSc, smul_eq_mul]
            _ ≤ n ^ 2 * b := by
                rw [sq, mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
        have hsub : F1 ⊆ B' l ∪ bad := by
          intro x hx
          have hx' := Finset.mem_filter.1 hx
          rw [Finset.mem_union]
          by_cases hb : ∃ s ∈ S, D x s ∈ NLb
          · exact Or.inr (Finset.mem_filter.2 ⟨hx'.1, hb⟩)
          · push_neg at hb
            exact Or.inl (Finset.mem_filter.2 ⟨hx'.1, hx'.2, hb⟩)
        have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have hY1 : b ≤ Y := by
          have : 1 ≤ M ^ (e - 1) := Nat.one_le_pow _ _ (by omega)
          calc b = 1 * b := by ring
            _ ≤ M ^ (e - 1) * b := Nat.mul_le_mul_right _ this
        have h2 : n ^ 2 * b ≤ n ^ 2 * Y := Nat.mul_le_mul_left _ hY1
        have h3 : Y ≤ n ^ 2 * Y := by
          have : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ hn
          nlinarith
        have h4 : Y * (4 * n ^ 2) = 4 * (n ^ 2 * Y) := by ring
        omega
      · rw [hL'c]; omega
    exact ih (insert c T) L' B' ρ' (e - 1) hL'c (by omega) hInv

end greedy

/-- the constants `G_j`, indexed by `n - 1 - j` -/
def Gc (R n : ℕ) : ℕ → ℕ
  | 0 => 1
  | i + 1 => n * Mj R n (Gc R n i) ^ n

theorem assert_all (D : P → P → ℝ) (hsym : ∀ x y, D x y = D y x) (R : ℕ) (hD : RankLE D R)
    (X : Finset P) (n Λ : ℕ) (hn : 1 ≤ n) (hfree : ∀ U ⊆ X, U.card = n → ¬ Rb D U)
    (hFR : FR D X (Kn n) Λ) :
    ∀ i j, j + i + 1 = n → Assert D X Λ j (Gc R n i) := by
  classical
  intro i
  induction i with
  | zero =>
    intro j hj S W b hSX hSc hSrb hWX hWS hW hmult hΛb hb1
    have : W = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      have hxS : x ∉ S := Finset.disjoint_left.1 hWS hx
      exact hfree (insert x S) (Finset.insert_subset (hWX hx) hSX)
        (by rw [Finset.card_insert_of_notMem hxS, hSc]; omega) (hW x hx)
    rw [this]; simp
  | succ i ih =>
    intro j hj S W b hSX hSc hSrb hWX hWS hW hmult hΛb hb1
    have hA := ih (j + 1) (by omega)
    by_contra hcon
    push_neg at hcon
    set M := Mj R n (Gc R n i)
    set m := n - j
    have hm : m * (M ^ n * b) ≤ W.card := by
      have : Gc R n (i + 1) * b = n * (M ^ n * b) := by simp only [Gc, M]; ring
      have h2 : m * (M ^ n * b) ≤ n * (M ^ n * b) := Nat.mul_le_mul_right _ (by omega)
      omega
    obtain ⟨B, hB1, hB2⟩ := partition (M ^ n * b) m W hm
    have hInv : Inv D R n j (Gc R n i) S W b ∅ (range m) B (fun _ _ => 0) n := by
      refine ⟨Finset.empty_subset _, ?_, by simpa using hSrb, by simp, by simp, by simp, ?_, ?_,
        ?_, by simp, ?_, ?_⟩
      · simp only [Finset.card_empty, Finset.card_range]; omega
      · intro l hl; exact (hB1 l (Finset.mem_range.1 hl)).1
      · intro l hl x hx s hs
        have hxW := (hB1 l (Finset.mem_range.1 hl)).1 hx
        have hxS : x ∉ S := Finset.disjoint_left.1 hWS hxW
        refine ⟨by simpa using rb_insert_new hsym hxS (hW x hxW) s hs, by simp⟩
      · intro l hl l' hl' hne
        exact hB2 l (Finset.mem_range.1 hl) l' (Finset.mem_range.1 hl') hne
      · intro l hl; rw [(hB1 l (Finset.mem_range.1 hl)).2]
      · simp only [Finset.card_range]; omega
    exact greedy D hsym R hD X n Λ hn hfree hFR j (Gc R n i) hA S W b hSX hSc hWX hWS hW hmult
      hΛb hb1 m ∅ (range m) B (fun _ _ => 0) n (by simp) (by omega) hInv

/-- **the combinatorial core**: a rainbow-`n`-free set with the forbidden-rectangle property
has at most `G₀ · max Λ 1` points -/
theorem comb_main (D : P → P → ℝ) (hsym : ∀ x y, D x y = D y x) (R : ℕ) (hD : RankLE D R)
    (X : Finset P) (n Λ : ℕ) (hn : 1 ≤ n) (hfree : ∀ U ⊆ X, U.card = n → ¬ Rb D U)
    (hFR : FR D X (Kn n) Λ) : X.card ≤ Gc R n (n - 1) * max Λ 1 := by
  have := assert_all D hsym R hD X n Λ hn hfree hFR (n - 1) 0 (by omega)
  exact this ∅ X (max Λ 1) (Finset.empty_subset _) (by simp) (by intro x hx; simp at hx)
    le_rfl (Finset.disjoint_empty_right _)
    (by
      intro x _ a ha y hy u _ v _ hay
      simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at ha hy
      exact absurd (ha.trans hy.symm) hay)
    (by simp) (le_max_left _ _) (le_max_right _ _)

end Erdos1088
