import Erdos452.F13
/-! # The cut index for large active sets -/
open Real Finset
namespace Erdos452

open Classical

def inLow (t j p : ℕ) : Prop := ∃ i : Fin (J t), p ∈ Pset t i ∧ (i : ℕ) < j
def inUp (t j p : ℕ) : Prop := ∃ i : Fin (J t), p ∈ Pset t i ∧ j ≤ (i : ℕ)

lemma idx_unique (t : ℕ) (ht : 1 ≤ t) {p : ℕ} {i i' : Fin (J t)} (h : p ∈ Pset t i)
    (h' : p ∈ Pset t i') : i = i' := by
  by_contra hne
  exact Finset.disjoint_left.1 (Pset_disjoint t ht (fun e => hne (Fin.ext e))) h h'

lemma below_low (t : ℕ) (ht : 1 ≤ t) (j : ℕ) (S : Finset ℕ) : Below t j (S.filter (inLow t j)) := by
  intro p hp i hi
  obtain ⟨i', hi', hlt⟩ := (Finset.mem_filter.1 hp).2
  rw [idx_unique t ht hi hi']; exact hlt

lemma above_up (t : ℕ) (ht : 1 ≤ t) (j : ℕ) (S : Finset ℕ) : Above t j (S.filter (inUp t j)) := by
  intro p hp i hi
  obtain ⟨i', hi', hle⟩ := (Finset.mem_filter.1 hp).2
  rw [idx_unique t ht hi hi']; exact hle

lemma low_up_disjoint (t : ℕ) (ht : 1 ≤ t) (j : ℕ) (S : Finset ℕ) :
    Disjoint (S.filter (inLow t j)) (S.filter (inUp t j)) := by
  rw [Finset.disjoint_left]
  intro p hp hp'
  obtain ⟨i, hi, hlt⟩ := (Finset.mem_filter.1 hp).2
  obtain ⟨i', hi', hle⟩ := (Finset.mem_filter.1 hp').2
  rw [idx_unique t ht hi hi'] at hlt; omega

lemma low_union_up (t : ℕ) (j : ℕ) {S : Finset ℕ} (hS : S ⊆ Pall t) :
    S.filter (inLow t j) ∪ S.filter (inUp t j) = S := by
  ext p
  simp only [Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (h | h) <;> exact h.1
  · intro hp
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 (hS hp)
    by_cases h : (i : ℕ) < j
    · exact Or.inl ⟨hp, i, hi, h⟩
    · exact Or.inr ⟨hp, i, hi, by omega⟩

lemma parts_le_of_kap_pos (t : ℕ) (ht : 1 ≤ t) {S : Finset ℕ} (hS : S ⊆ Pall t) (hk : 0 < kap t S)
    (i : Fin (J t)) : (S.filter (· ∈ Pset t i)).card ≤ m t := by
  unfold kap at hk
  obtain ⟨T, hT⟩ := Finset.card_pos.1 hk
  rw [Finset.mem_filter] at hT
  have h1 := (subset_Tunion_iff t ht hS hT.1).1 hT.2 i
  have h2 : T i ∈ (Pset t i).powersetCard (m t) := Fintype.mem_piFinset.1 hT.1 i
  rw [Finset.mem_powersetCard] at h2
  rw [← h2.2]; exact Finset.card_le_card h1

lemma up_zero (t : ℕ) {S : Finset ℕ} (hS : S ⊆ Pall t) : (S.filter (inUp t 0)).card = S.card := by
  congr 1
  apply Finset.filter_true_of_mem
  intro p hp
  obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 (hS hp)
  exact ⟨i, hi, Nat.zero_le _⟩

lemma up_J (t : ℕ) (S : Finset ℕ) : (S.filter (inUp t (J t))).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro p - ⟨i, -, hi⟩
  have := i.2; omega

lemma up_le_succ (t j : ℕ) (S : Finset ℕ) :
    (S.filter (inUp t j)).card ≤ (S.filter (inUp t (j + 1))).card + (S.filter (· ∈ Pset t j)).card := by
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro p hp
  rw [Finset.mem_filter] at hp
  obtain ⟨i, hi, hle⟩ := hp.2
  rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
  by_cases h : (i : ℕ) = j
  · right; exact ⟨hp.1, h ▸ hi⟩
  · left; exact ⟨hp.1, i, hi, by omega⟩

lemma cut_exists (t : ℕ) {S : Finset ℕ} (hS : S ⊆ Pall t) (hm : 1 ≤ m t) (hSm : m t ≤ S.card)
    (hparts : ∀ i : Fin (J t), (S.filter (· ∈ Pset t i)).card ≤ m t) :
    ∃ j < J t, m t ≤ (S.filter (inUp t j)).card ∧ (S.filter (inUp t j)).card ≤ 2 * m t := by
  set P : ℕ → Prop := fun j => m t ≤ (S.filter (inUp t j)).card
  set j := Nat.findGreatest P (J t)
  have hP0 : P 0 := by show m t ≤ _; rw [up_zero t hS]; exact hSm
  have hPj : P j := Nat.findGreatest_spec (P := P) (Nat.zero_le _) hP0
  have hjle : j ≤ J t := Nat.findGreatest_le _
  have hjlt : j < J t := by
    rcases Nat.lt_or_ge j (J t) with h | h
    · exact h
    · have : j = J t := le_antisymm hjle h
      have h2 := hPj; simp only [P] at h2; rw [this, up_J] at h2; omega
  have hnext : ¬ P (j + 1) := Nat.findGreatest_is_greatest (Nat.lt_succ_self j) (by omega)
  simp only [P, not_le] at hnext
  refine ⟨j, hjlt, hPj, ?_⟩
  have h1 := up_le_succ t j S
  have h2 := hparts ⟨j, hjlt⟩
  simp only at h2
  omega

/-- Decomposition of a large active set at its cut index. -/
lemma large_decomp (t : ℕ) (ht : 1 ≤ t) {S : Finset ℕ} (hS : S ⊆ Pall t) (hk : 0 < kap t S)
    (hm : 1 ≤ m t) (hSm : m t ≤ S.card) :
    ∃ j < J t, ∃ A B : Finset ℕ, A ⊆ Pall t ∧ Below t j A ∧ B ⊆ Pall t ∧ Above t j B ∧
      m t ≤ B.card ∧ B.card ≤ 2 * m t ∧ Disjoint A B ∧ S = A ∪ B := by
  obtain ⟨j, hj, h1, h2⟩ := cut_exists t hS hm hSm (parts_le_of_kap_pos t ht hS hk)
  refine ⟨j, hj, S.filter (inLow t j), S.filter (inUp t j), (Finset.filter_subset _ _).trans hS,
    below_low t ht j S, (Finset.filter_subset _ _).trans hS, above_up t ht j S, h1, h2,
    low_up_disjoint t ht j S, (low_union_up t j hS).symm⟩

end Erdos452
