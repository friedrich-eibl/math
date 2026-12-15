import Erdos1088.Statement
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The lower bound `f_d(n) ≥ C(d+1, s) + 2`

The indicator vectors of the `s`-subsets of `{0, …, d}` and their centroid lie in a `d`-flat of
`ℝ^{d+1}`. Pairs of indicator vectors have only `s` distinct distances, and the centroid is
equidistant from all of them.
-/

open Finset Module

namespace Erdos1088

noncomputable section

local notation "E" m => EuclideanSpace ℝ (Fin m)

/-- the indicator vector of `A` -/
def ind {m : ℕ} (A : Finset (Fin m)) : E m := WithLp.toLp 2 (fun i => if i ∈ A then (1 : ℝ) else 0)

/-- the constant vector -/
def cst (m : ℕ) (c : ℝ) : E m := WithLp.toLp 2 (fun _ => c)

lemma ind_apply {m : ℕ} (A : Finset (Fin m)) (i : Fin m) :
    ind A i = if i ∈ A then (1 : ℝ) else 0 := rfl

lemma dist_ind {m : ℕ} (A B : Finset (Fin m)) (hc : A.card = B.card) :
    dist (ind A) (ind B) = Real.sqrt (2 * (A \ B).card) := by
  rw [EuclideanSpace.dist_eq]
  congr 1
  have h1 : ∀ i, dist (ind A i) (ind B i) ^ 2 =
      (if i ∈ A \ B then (1 : ℝ) else 0) + (if i ∈ B \ A then (1 : ℝ) else 0) := by
    intro i
    rw [Real.dist_eq, sq_abs, ind_apply, ind_apply]
    by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> simp [ha, hb]
  simp only [h1, Finset.sum_add_distrib, Finset.sum_boole, Finset.filter_mem_eq_inter,
    Finset.univ_inter]
  have e1 := Finset.card_sdiff_add_card_inter A B
  have e2 := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm] at e2
  have : (B \ A).card = (A \ B).card := by omega
  rw [this]; push_cast; ring

lemma dist_ind_cst {m : ℕ} (A : Finset (Fin m)) (c : ℝ) :
    dist (ind A) (cst m c) = Real.sqrt (A.card * (1 - c) ^ 2 + (m - A.card) * c ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  congr 1
  have h1 : ∀ i, dist (ind A i) (cst m c i) ^ 2 =
      (if i ∈ A then (1 - c) ^ 2 else 0) + (if i ∈ A then 0 else c ^ 2) := by
    intro i
    rw [Real.dist_eq, sq_abs, ind_apply]
    by_cases ha : i ∈ A <;> simp [ha, cst]
  simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul, Finset.sum_ite, Finset.sum_const_zero, zero_add, add_zero]
  have : (Finset.univ.filter (fun i => i ∉ A)).card = m - A.card := by
    rw [Finset.filter_not, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  rw [this, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hle : A.card ≤ m := by simpa using Finset.card_le_univ A
  push_cast [hle]
  ring

/-- the sum of coordinates -/
def sumL (m : ℕ) : (E m) →ₗ[ℝ] ℝ where
  toFun x := ∑ i, x i
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum]

lemma finrank_ker_sumL (d : ℕ) : finrank ℝ (LinearMap.ker (sumL (d + 1))) = d := by
  have h := LinearMap.finrank_range_add_finrank_ker (sumL (d + 1))
  have hr : LinearMap.range (sumL (d + 1)) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro t
    refine ⟨cst (d + 1) (t / (d + 1)), ?_⟩
    simp only [sumL, LinearMap.coe_mk, AddHom.coe_mk, cst, PiLp.toLp_apply, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  rw [hr, finrank_top, Module.finrank_self, finrank_euclideanSpace_fin] at h
  omega

/-- **The lower bound.** -/
theorem lowerBound_main : LowerBoundStatement := by
  classical
  intro n d hn hd
  set s := n.choose 2 - 1 with hs
  have hchoose : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
  have hs2 : 2 ≤ s := by
    have : 6 ≤ n * (n - 1) := by
      have : 2 ≤ n - 1 := by omega
      nlinarith
    omega
  -- the flat and its identification with `ℝ^d`
  set H := LinearMap.ker (sumL (d + 1))
  set ι : H ≃ₗᵢ[ℝ] E d :=
    ((stdOrthonormalBasis ℝ H).reindex (finCongr (finrank_ker_sumL d))).repr
  set q : ℝ := (s : ℝ) / (d + 1)
  have hq1 : q < 1 := by
    rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : s < d + 1)
  set c := cst (d + 1) q
  have hmem : ∀ A : Finset (Fin (d + 1)), A.card = s → ind A - c ∈ H := by
    intro A hA
    simp only [H, LinearMap.mem_ker, sumL, LinearMap.coe_mk, AddHom.coe_mk, PiLp.sub_apply,
      Finset.sum_sub_distrib, ind_apply, c, cst, PiLp.toLp_apply, Finset.sum_boole,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter, hA, sub_eq_zero]
    simp only [q]; push_cast; field_simp
  let v : Finset (Fin (d + 1)) → E d := fun A =>
    if h : A.card = s then ι ⟨ind A - c, hmem A h⟩ else 0
  set P := (Finset.univ : Finset (Fin (d + 1))).powersetCard s
  have hv' : ∀ A (h : A.card = s), v A = ι ⟨ind A - c, hmem A h⟩ := by
    intro A h
    simp only [v, dif_pos h]
  have hv : ∀ A (hA : A ∈ P), v A = ι ⟨ind A - c, hmem A (Finset.mem_powersetCard.1 hA).2⟩ :=
    fun A hA => hv' A (Finset.mem_powersetCard.1 hA).2
  set o : E d := ι 0
  -- distances
  have hdist : ∀ A ∈ P, ∀ B ∈ P, dist (v A) (v B) = Real.sqrt (2 * (A \ B).card) := by
    intro A hA B hB
    rw [hv A hA, hv B hB, LinearIsometryEquiv.dist_map, Subtype.dist_eq, dist_sub_right]
    exact dist_ind A B (by rw [(Finset.mem_powersetCard.1 hA).2, (Finset.mem_powersetCard.1 hB).2])
  have hdisto : ∀ A ∈ P, dist o (v A) =
      Real.sqrt (s * (1 - q) ^ 2 + ((d + 1 : ℕ) - s) * q ^ 2) := by
    intro A hA
    rw [hv A hA, LinearIsometryEquiv.dist_map, dist_comm, Subtype.dist_eq]
    simp only [ZeroMemClass.coe_zero, dist_zero_right, ← dist_eq_norm]
    rw [dist_ind_cst, (Finset.mem_powersetCard.1 hA).2]
  have hvinj : ∀ A ∈ P, ∀ B ∈ P, v A = v B → A = B := by
    intro A hA B hB he
    have h1 := hdist A hA B hB
    rw [he, dist_self] at h1
    have h2 : (A \ B).card = 0 := by
      have := (Real.sqrt_eq_zero (by positivity)).1 h1.symm
      exact_mod_cast (by linarith : ((A \ B).card : ℝ) = 0)
    have h3 : A ⊆ B := Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 h2)
    exact Finset.eq_of_subset_of_card_le h3
      (by rw [(Finset.mem_powersetCard.1 hA).2, (Finset.mem_powersetCard.1 hB).2])
  have hvo : ∀ A ∈ P, v A ≠ o := by
    intro A hA he
    rw [hv A hA] at he
    have := congrArg Subtype.val (ι.injective he)
    simp only [ZeroMemClass.coe_zero, sub_eq_zero] at this
    obtain ⟨i, hi⟩ : A.Nonempty := by
      rw [← Finset.card_pos, (Finset.mem_powersetCard.1 hA).2]; omega
    have := congrArg (fun x : E (d + 1) => x i) this
    simp only [ind_apply, hi, if_true, c, cst, PiLp.toLp_apply] at this
    linarith
  -- the set
  refine ⟨insert o (P.image v), ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem, Finset.card_image_of_injOn, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
    · intro A hA B hB he; exact hvinj A hA B hB he
    · intro h
      obtain ⟨A, hA, he⟩ := Finset.mem_image.1 h
      exact hvo A hA he
  intro S hS hSc hrb
  by_cases hoS : o ∈ S
  · -- the centre is equidistant from all other points
    have h1 : 1 < (S.erase o).card := by rw [Finset.card_erase_of_mem hoS]; omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 h1
    have haS := Finset.mem_of_mem_erase ha
    have hbS := Finset.mem_of_mem_erase hb
    have hao := Finset.ne_of_mem_erase ha
    have hbo := Finset.ne_of_mem_erase hb
    have hamem := hS haS
    have hbmem := hS hbS
    rw [Finset.mem_insert] at hamem hbmem
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 (hamem.resolve_left hao)
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 (hbmem.resolve_left hbo)
    have := hrb o hoS (v A) haS o hoS (v B) hbS (Ne.symm hao) (Ne.symm hbo)
      (by rw [hdisto A hA, hdisto B hB])
    rw [Sym2.eq_iff] at this
    rcases this with h | h
    · exact hab h.2
    · exact hbo h.1.symm
  · -- only `s` distances among the indicator points
    have hSsub : ∀ x ∈ S, ∃ A ∈ P, v A = x := by
      intro x hx
      have := hS hx
      rw [Finset.mem_insert] at this
      exact Finset.mem_image.1 (this.resolve_left (fun h => hoS (h ▸ hx)))
    set Dset := (Finset.Icc 1 s).image (fun k : ℕ => Real.sqrt (2 * k))
    have hDc : Dset.card ≤ s := Finset.card_image_le.trans (by simp)
    set f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun p => dist p.1 p.2
    have himg : S.offDiag.image f ⊆ Dset := by
      intro t ht
      obtain ⟨⟨x, y⟩, hp, rfl⟩ := Finset.mem_image.1 ht
      obtain ⟨hx, hy, hxy⟩ := Finset.mem_offDiag.1 hp
      obtain ⟨A, hA, rfl⟩ := hSsub x hx
      obtain ⟨B, hB, rfl⟩ := hSsub y hy
      have hAB : A ≠ B := fun h => hxy (h ▸ rfl)
      refine Finset.mem_image.2 ⟨(A \ B).card, Finset.mem_Icc.2 ⟨?_, ?_⟩, (hdist A hA B hB).symm⟩
      · rw [Nat.one_le_iff_ne_zero, Ne, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
        intro hsub
        exact hAB (Finset.eq_of_subset_of_card_le hsub
          (by rw [(Finset.mem_powersetCard.1 hA).2, (Finset.mem_powersetCard.1 hB).2]))
      · rw [← (Finset.mem_powersetCard.1 hA).2]
        exact Finset.card_le_card Finset.sdiff_subset
    have hfib : ∀ t ∈ S.offDiag.image f, (S.offDiag.filter (fun p => f p = t)).card ≤ 2 := by
      intro t ht
      obtain ⟨⟨x, y⟩, hp, rfl⟩ := Finset.mem_image.1 ht
      obtain ⟨hx, hy, hxy⟩ := Finset.mem_offDiag.1 hp
      refine (Finset.card_le_card (t := {(x, y), (y, x)}) ?_).trans Finset.card_le_two
      intro p hp'
      obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp'
      obtain ⟨hu, hv', huv⟩ := Finset.mem_offDiag.1 hp1
      have := hrb p.1 hu p.2 hv' x hx y hy huv hxy hp2
      rw [Sym2.eq_iff] at this
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases this with h | h
      · left; exact Prod.ext h.1 h.2
      · right; exact Prod.ext h.1 h.2
    have hcard := Finset.card_le_mul_card_image S.offDiag 2 hfib
    rw [Finset.offDiag_card, hSc] at hcard
    have h1 := Finset.card_le_card himg
    have h2 : n * n - n = n * (n - 1) := by
      rw [Nat.mul_sub_one]
    omega

end

end Erdos1088
