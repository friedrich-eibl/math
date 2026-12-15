import Erdos1088.Rect3

/-!
# Rainbow sets and a row-support lemma
-/

open Finset

namespace Erdos1088

/-! ### the support of a bounded-rank matrix is controlled by a few rows -/

lemma row_support {P Q : Type*} [DecidableEq P] (F : P → Q → ℝ) (p : ℕ) (hF : RankLE F p)
    (E : Finset P) :
    ∃ Rw ⊆ E, Rw.card ≤ p ∧ ∀ c ∈ E, ∀ x, (∀ r ∈ Rw, F r x = 0) → F c x = 0 := by
  classical
  obtain ⟨f, g, hfg⟩ := hF
  let v : E → (Fin p → ℝ) := fun c k => f k c.1
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' ℝ v
  haveI : Finite κ := Finite.of_injective a ha
  haveI : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ ≤ p := by
    have := hli.fintype_card_le_finrank
    simpa using this
  refine ⟨Finset.univ.image (fun k : κ => (a k).1), ?_, ?_, ?_⟩
  · intro r hr
    rw [Finset.mem_image] at hr
    obtain ⟨k, -, rfl⟩ := hr
    exact (a k).2
  · exact (Finset.card_image_le).trans (by simpa using hcard)
  · intro c hc x hx
    let φ : (Fin p → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun w => ∑ k, w k * g k x
        map_add' := fun w w' => by simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun s w => by simp [Finset.mul_sum, mul_assoc] }
    have hφ : ∀ c' : E, φ (v c') = F c'.1 x := fun c' => by
      simp [φ, v, hfg]
    have hle : Submodule.span ℝ (Set.range (v ∘ a)) ≤ LinearMap.ker φ := by
      rw [Submodule.span_le]
      rintro w ⟨k, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, Function.comp_apply]
      rw [hφ]
      exact hx _ (Finset.mem_image.2 ⟨k, Finset.mem_univ _, rfl⟩)
    have hmem : v ⟨c, hc⟩ ∈ Submodule.span ℝ (Set.range (v ∘ a)) := by
      rw [hspan]; exact Submodule.subset_span ⟨⟨c, hc⟩, rfl⟩
    have := hle hmem
    rw [LinearMap.mem_ker, hφ] at this
    exact this

/-! ### rainbow sets -/

variable {P : Type*} [DecidableEq P] (D : P → P → ℝ)

/-- a set is rainbow if distinct unordered pairs carry distinct labels -/
def Rb (S : Finset P) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ u ∈ S, ∀ v ∈ S, x ≠ y → u ≠ v → D x y = D u v →
    (x = u ∧ y = v) ∨ (x = v ∧ y = u)

/-- the labels of the pairs of `U` -/
noncomputable def Lab (U : Finset P) : Finset ℝ :=
  ((U ×ˢ U).filter (fun p => p.1 ≠ p.2)).image (fun p => D p.1 p.2)

variable {D}

lemma mem_Lab {U : Finset P} {t : ℝ} : t ∈ Lab D U ↔ ∃ u ∈ U, ∃ v ∈ U, u ≠ v ∧ D u v = t := by
  unfold Lab
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨u, v, ⟨⟨hu, hv⟩, huv⟩, rfl⟩; exact ⟨u, hu, v, hv, huv, rfl⟩
  · rintro ⟨u, hu, v, hv, huv, rfl⟩; exact ⟨u, v, ⟨⟨hu, hv⟩, huv⟩, rfl⟩

lemma Lab_card_le (U : Finset P) : (Lab D U).card ≤ U.card ^ 2 := by
  unfold Lab
  refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
  rw [Finset.card_product, sq]

lemma Lab_mono {U U' : Finset P} (h : U ⊆ U') : Lab D U ⊆ Lab D U' := by
  intro t ht
  rw [mem_Lab] at ht ⊢
  obtain ⟨u, hu, v, hv, huv, rfl⟩ := ht
  exact ⟨u, h hu, v, h hv, huv, rfl⟩

variable (hsym : ∀ x y, D x y = D y x)
include hsym

lemma mem_Lab_insert {c : P} {U : Finset P} {t : ℝ} (h : t ∈ Lab D (insert c U)) :
    t ∈ Lab D U ∨ ∃ u ∈ U, D c u = t := by
  rw [mem_Lab] at h
  obtain ⟨u, hu, v, hv, huv, rfl⟩ := h
  rw [Finset.mem_insert] at hu hv
  rcases hu with rfl | hu <;> rcases hv with rfl | hv
  · exact absurd rfl huv
  · exact Or.inr ⟨v, hv, rfl⟩
  · exact Or.inr ⟨u, hu, hsym _ _⟩
  · exact Or.inl (mem_Lab.2 ⟨u, hu, v, hv, huv, rfl⟩)

omit hsym in
lemma rb_mono {U U' : Finset P} (h : U ⊆ U') (hU' : Rb D U') : Rb D U :=
  fun x hx y hy u hu v hv => hU' x (h hx) y (h hy) u (h hu) v (h hv)

omit hsym in
lemma rb_insert_inj {c : P} {U : Finset P} (hc : c ∉ U) (h : Rb D (insert c U)) :
    ∀ u ∈ U, ∀ u' ∈ U, D c u = D c u' → u = u' := by
  intro u hu u' hu' he
  have hcu : c ≠ u := fun h' => hc (h' ▸ hu)
  have hcu' : c ≠ u' := fun h' => hc (h' ▸ hu')
  rcases h c (Finset.mem_insert_self _ _) u (Finset.mem_insert_of_mem hu) c
    (Finset.mem_insert_self _ _) u' (Finset.mem_insert_of_mem hu') hcu hcu' he with h1 | h1
  · exact h1.2
  · exact absurd h1.1 hcu'

lemma rb_insert_new {c : P} {U : Finset P} (hc : c ∉ U) (h : Rb D (insert c U)) :
    ∀ u ∈ U, D c u ∉ Lab D U := by
  intro u hu ht
  rw [mem_Lab] at ht
  obtain ⟨x, hx, y, hy, hxy, he⟩ := ht
  have hcu : c ≠ u := fun h' => hc (h' ▸ hu)
  rcases h c (Finset.mem_insert_self _ _) u (Finset.mem_insert_of_mem hu) x
    (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hcu hxy he.symm with h1 | h1
  · exact hc (h1.1 ▸ hx)
  · exact hc (h1.1 ▸ hy)

lemma rb_insert {c : P} {U : Finset P} (hc : c ∉ U) (hU : Rb D U)
    (hinj : ∀ u ∈ U, ∀ u' ∈ U, D c u = D c u' → u = u')
    (hnew : ∀ u ∈ U, D c u ∉ Lab D U) : Rb D (insert c U) := by
  have hne : ∀ u ∈ U, c ≠ u := fun u hu h => hc (h ▸ hu)
  have hlab : ∀ u ∈ U, ∀ x ∈ U, ∀ y ∈ U, x ≠ y → D c u ≠ D x y := fun u hu x hx y hy hxy he =>
    hnew u hu (mem_Lab.2 ⟨x, hx, y, hy, hxy, he.symm⟩)
  intro x hx y hy u hu v hv hxy huv he
  rw [Finset.mem_insert] at hx hy hu hv
  rcases hx with rfl | hx <;> rcases hy with rfl | hy <;> rcases hu with rfl | hu <;>
    rcases hv with rfl | hv
  all_goals first
    | exact absurd rfl hxy
    | exact absurd rfl huv
    | skip
  -- x = c, y ∈ U
  · exact Or.inl ⟨rfl, hinj y hy v hv he⟩
  · exact Or.inr ⟨rfl, hinj y hy u hu (he.trans (hsym _ _))⟩
  · exact absurd he (hlab y hy u hu v hv huv)
  -- x ∈ U, y = c
  · exact Or.inr ⟨hinj x hx v hv ((hsym _ _).trans he), rfl⟩
  · exact Or.inl ⟨hinj x hx u hu ((hsym _ _).trans (he.trans (hsym _ _))), rfl⟩
  · exact absurd ((hsym _ _).trans he) (hlab x hx u hu v hv huv)
  -- x, y ∈ U
  · exact absurd he.symm (hlab v hv x hx y hy hxy)
  · exact absurd ((hsym _ _).trans he.symm) (hlab u hu x hx y hy hxy)
  · exact hU x hx y hy u hu v hv hxy huv he

end Erdos1088
