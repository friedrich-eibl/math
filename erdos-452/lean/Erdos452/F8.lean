import Erdos452.F7
open Real Finset
namespace Erdos452

open Classical in
/-- Mass bound: `∑_{S ⊆ P_{<j}} κ(S) ∏_{p∈S} φ(p) ≤ |Tset| ∏_{i<j} (1+Φ_i)^m`. -/
lemma mass_bound (t : ℕ) (ht : 1 ≤ t) (j : ℕ) (φ : ℕ → ℝ) (hφ0 : ∀ p, 0 ≤ φ p)
    (Φ : ℕ → ℝ) (hφ : ∀ i : Fin (J t), ∀ p ∈ Pset t i, φ p ≤ Φ i) :
    ∑ S ∈ (Pall t).powerset.filter (Below t j), (kap t S : ℝ) * ∏ p ∈ S, φ p
      ≤ (Tset t).card * ∏ i ∈ (univ : Finset (Fin (J t))).filter (fun i : Fin (J t) => (i : ℕ) < j),
          (1 + Φ (i : ℕ)) ^ (m t) := by
  rw [← double_count t (Below t j) (fun S => ∏ p ∈ S, φ p)]
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro T hT
  set L := (univ : Finset (Fin (J t))).filter (fun i : Fin (J t) => (i : ℕ) < j)
  set low := L.biUnion T
  have hlow : (Tunion t T).powerset.filter (Below t j) = low.powerset := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨hS, hB⟩ p hp
      obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 (hS hp)
      have hiP := (Finset.mem_powersetCard.1 ((Fintype.mem_piFinset.1 hT) i)).1 hi
      exact Finset.mem_biUnion.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hB p hp i hiP⟩, hi⟩
    · intro hS
      refine ⟨fun p hp => ?_, fun p hp i hpi => ?_⟩
      · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 (hS hp)
        exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hi⟩
      · obtain ⟨i', hi'L, hi'⟩ := Finset.mem_biUnion.1 (hS hp)
        have hi'P := (Finset.mem_powersetCard.1 ((Fintype.mem_piFinset.1 hT) i')).1 hi'
        by_cases hii : i = i'
        · subst hii; exact (Finset.mem_filter.1 hi'L).2
        · exact absurd hi'P (Finset.disjoint_left.1 (Pset_disjoint t ht (fun h => hii (Fin.ext h))) hpi)
  rw [hlow]
  have hsum : ∑ S ∈ low.powerset, ∏ p ∈ S, φ p = ∏ p ∈ low, (φ p + 1) := by
    rw [Finset.prod_add]; simp
  rw [hsum]
  have hdisj : (L : Set (Fin (J t))).PairwiseDisjoint T := by
    intro i _ i' _ hii
    have h1 := (Finset.mem_powersetCard.1 ((Fintype.mem_piFinset.1 hT) i)).1
    have h2 := (Finset.mem_powersetCard.1 ((Fintype.mem_piFinset.1 hT) i')).1
    exact Finset.disjoint_of_subset_left h1 (Finset.disjoint_of_subset_right h2
      (Pset_disjoint t ht (fun h => hii (Fin.ext h))))
  rw [Finset.prod_biUnion hdisj]
  apply Finset.prod_le_prod₀
  · intro i _; exact Finset.prod_nonneg (fun p _ => by linarith [hφ0 p])
  · intro i _
    have hTi := Finset.mem_powersetCard.1 ((Fintype.mem_piFinset.1 hT) i)
    calc ∏ p ∈ T i, (φ p + 1) ≤ ∏ _p ∈ T i, (1 + Φ i) := by
          apply Finset.prod_le_prod₀
          · intro p _; linarith [hφ0 p]
          · intro p hp; linarith [hφ i p (hTi.1 hp)]
      _ = (1 + Φ i) ^ (m t) := by rw [Finset.prod_const, hTi.2]

end Erdos452
