import Erdos452.F4
/-! # Averaging over the selected sets `T` -/
open Real Finset
namespace Erdos452

def Pall (t : ℕ) : Finset ℕ := (univ : Finset (Fin (J t))).biUnion (fun j => Pset t j)

/-- `κ(S) = #{T : S ⊆ U(T)}`. -/
def kap (t : ℕ) (S : Finset ℕ) : ℕ := ((Tset t).filter (fun T => S ⊆ Tunion t T)).card

lemma Tunion_subset_Pall {t : ℕ} {T : Fin (J t) → Finset ℕ} (hT : T ∈ Tset t) :
    Tunion t T ⊆ Pall t := by
  intro p hp
  obtain ⟨j, hj⟩ := mem_Tunion hT hp
  exact Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hj⟩

/-- Double counting. -/
lemma double_count (t : ℕ) (P : Finset ℕ → Prop) [DecidablePred P] (φ : Finset ℕ → ℝ) :
    ∑ T ∈ Tset t, ∑ S ∈ (Tunion t T).powerset.filter P, φ S
      = ∑ S ∈ (Pall t).powerset.filter P, (kap t S : ℝ) * φ S := by
  rw [Finset.sum_comm' (t' := (Pall t).powerset.filter P)
      (s' := fun S => (Tset t).filter (fun T => S ⊆ Tunion t T))]
  · apply Finset.sum_congr rfl; intro S _
    rw [Finset.sum_const, nsmul_eq_mul]; rfl
  · intro T S
    simp only [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨hT, hS, hP⟩
      exact ⟨⟨hT, hS⟩, ⟨hS.trans (Tunion_subset_Pall hT), hP⟩⟩
    · rintro ⟨⟨hT, hS⟩, ⟨-, hP⟩⟩
      exact ⟨hT, hS, hP⟩

lemma subset_Tunion_iff (t : ℕ) (ht : 1 ≤ t) {S : Finset ℕ} (hS : S ⊆ Pall t)
    {T : Fin (J t) → Finset ℕ} (hT : T ∈ Tset t) :
    S ⊆ Tunion t T ↔ ∀ j : Fin (J t), S.filter (· ∈ Pset t j) ⊆ T j := by
  constructor
  · intro h j p hp
    obtain ⟨hpS, hpj⟩ := Finset.mem_filter.1 hp
    obtain ⟨j', hj'⟩ := Finset.mem_biUnion.1 (h hpS)
    have hsub := (Finset.mem_powersetCard.1 ((Fintype.mem_piFinset.1 hT) j')).1
    by_cases hjj : j = j'
    · subst hjj; exact hj'.2
    · exfalso
      have := Finset.disjoint_left.1 (Pset_disjoint t ht (fun h => hjj (Fin.ext h))) hpj
      exact this (hsub hj'.2)
  · intro h p hp
    obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 (hS hp)
    exact Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, h j (Finset.mem_filter.2 ⟨hp, hj⟩)⟩

/-- Product formula for `κ`. -/
lemma kap_prod (t : ℕ) (ht : 1 ≤ t) {S : Finset ℕ} (hS : S ⊆ Pall t) :
    kap t S = ∏ j : Fin (J t),
      (((Pset t j).powersetCard (m t)).filter (fun X => S.filter (· ∈ Pset t j) ⊆ X)).card := by
  unfold kap
  rw [← Fintype.card_piFinset]
  congr 1
  ext T
  simp only [Finset.mem_filter, Fintype.mem_piFinset]
  constructor
  · rintro ⟨hT, hS'⟩
    exact fun j => ⟨(Fintype.mem_piFinset.1 hT) j, (subset_Tunion_iff t ht hS hT).1 hS' j⟩
  · intro h
    have hT : T ∈ Tset t := Fintype.mem_piFinset.2 (fun j => (h j).1)
    exact ⟨hT, (subset_Tunion_iff t ht hS hT).2 (fun j => (h j).2)⟩

end Erdos452
