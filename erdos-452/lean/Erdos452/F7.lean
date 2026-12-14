import Erdos452.F6
open Real Finset
namespace Erdos452

def Below (t j : ℕ) (A : Finset ℕ) : Prop := ∀ p ∈ A, ∀ i : Fin (J t), p ∈ Pset t i → (i : ℕ) < j
def Above (t j : ℕ) (B : Finset ℕ) : Prop := ∀ p ∈ B, ∀ i : Fin (J t), p ∈ Pset t i → j ≤ (i : ℕ)

lemma card_eq_sum_parts (t : ℕ) (ht : 1 ≤ t) {B : Finset ℕ} (hB : B ⊆ Pall t) :
    B.card = ∑ i : Fin (J t), (B.filter (· ∈ Pset t i)).card := by
  have e : B = (univ : Finset (Fin (J t))).biUnion (fun i => B.filter (· ∈ Pset t i)) := by
    ext p; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · intro hp
      obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 (hB hp)
      exact ⟨i, hp, hi⟩
    · rintro ⟨i, hp, -⟩; exact hp
  conv_lhs => rw [e]
  rw [Finset.card_biUnion]
  intro i _ i' _ hii
  simp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro p hp hp'
  exact Finset.disjoint_left.1 (Pset_disjoint t ht (fun h => hii (Fin.ext h)))
    (Finset.mem_filter.1 hp).2 (Finset.mem_filter.1 hp').2

lemma kap_split (t : ℕ) (ht : 1 ≤ t)
    (hsup : ∀ i < J t, m t * 2 ^ bexp t i ≤ (Pset t i).card)
    (j : ℕ) {A B : Finset ℕ} (hA : A ⊆ Pall t) (hB : B ⊆ Pall t)
    (hAj : Below t j A) (hBj : Above t j B) :
    kap t (A ∪ B) * 2 ^ (bexp t j * B.card) ≤ kap t A := by
  have hAB : A ∪ B ⊆ Pall t := Finset.union_subset hA hB
  rw [kap_prod t ht hAB, kap_prod t ht hA, card_eq_sum_parts t ht hB, Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod 
  intro i _
  by_cases hij : (i : ℕ) < j
  · have hBi : B.filter (· ∈ Pset t i) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro p hp hpi; have := hBj p hp i hpi; omega
    have hABi : (A ∪ B).filter (· ∈ Pset t i) = A.filter (· ∈ Pset t i) := by
      rw [Finset.filter_union, hBi, Finset.union_empty]
    rw [hBi, hABi]; simp
  · push Not at hij
    have hAi : A.filter (· ∈ Pset t i) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro p hp hpi; have := hAj p hp i hpi; omega
    have hABi : (A ∪ B).filter (· ∈ Pset t i) = B.filter (· ∈ Pset t i) := by
      rw [Finset.filter_union, hAi, Finset.empty_union]
    rw [hAi, hABi]
    have hall : ((Pset t i).powersetCard (m t)).filter (fun X => (∅ : Finset ℕ) ⊆ X)
        = (Pset t i).powersetCard (m t) := by
      rw [Finset.filter_true_of_mem]; intro X _; exact Finset.empty_subset _
    rw [hall, Finset.card_powersetCard]
    have hb : bexp t j ≤ bexp t i := by
      rcases Nat.eq_or_lt_of_le hij with h | h
      · rw [h]
      · exact (bexp_lt t ht h).le
    calc (((Pset t i).powersetCard (m t)).filter (fun X => B.filter (· ∈ Pset t i) ⊆ X)).card
          * 2 ^ (bexp t j * (B.filter (· ∈ Pset t i)).card)
        ≤ (((Pset t i).powersetCard (m t)).filter (fun X => B.filter (· ∈ Pset t i) ⊆ X)).card
          * 2 ^ (bexp t i * (B.filter (· ∈ Pset t i)).card) := by
          gcongr
      _ ≤ (Pset t i).card.choose (m t) :=
          supersets_mul_pow_le _ _ (fun p hp => (Finset.mem_filter.1 hp).2) _ _ (hsup i i.2)

end Erdos452
