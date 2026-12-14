import Erdos452.Skeleton
open Real Finset
namespace Erdos452

lemma s_pos (t : ℕ) (ht : 1 ≤ t) : 1 ≤ s t := by
  unfold s; exact Nat.log_pos (by norm_num) (by omega)

lemma J_le (t : ℕ) (ht : 1 ≤ t) : J t ≤ t + 1 := by
  have : s t ≤ t + 1 := by unfold s; exact Nat.log_le_self 2 (t + 1)
  unfold J; omega

lemma hh_lt (t : ℕ) (ht : 1 ≤ t) : hh t < 2 ^ t := by
  have h1 : m t * (16 * (t + 1)) ≤ 2 ^ t := Nat.div_mul_le_self _ _
  have h2 : hh t ≤ M t := Nat.div_le_self _ _
  have h3 := J_le t ht
  have h4 : M t ≤ (t + 1) * m t := by unfold M; exact Nat.mul_le_mul_right _ h3
  have h5 : 0 < 2 ^ t := by positivity
  nlinarith

lemma bexp_lt (t : ℕ) (ht : 1 ≤ t) {j j' : ℕ} (h : j < j') : bexp t j < bexp t j' := by
  unfold bexp
  have := s_pos t ht
  have h3 : 3 ^ j < 3 ^ j' := Nat.pow_lt_pow_right (by norm_num) h
  have : 0 < s t ^ 3 := by positivity
  exact Nat.mul_lt_mul_of_pos_left h3 this

lemma four_Y_le (t : ℕ) (ht : 1 ≤ t) {j j' : ℕ} (h : j < j') : 4 * Y t j ≤ Y t j' := by
  unfold Y
  have hb : bexp t j + 2 ≤ bexp t j' := by
    unfold bexp
    have hs : 1 ≤ s t ^ 3 := Nat.one_le_pow _ _ (s_pos t ht)
    have h3 : 3 ^ (j + 1) ≤ 3 ^ j' := Nat.pow_le_pow_right (by norm_num) h
    have h3' : 1 ≤ 3 ^ j := Nat.one_le_pow _ _ (by norm_num)
    rw [pow_succ] at h3
    nlinarith
  calc 4 * 2 ^ (t + bexp t j) = 2 ^ (t + bexp t j + 2) := by ring
    _ ≤ 2 ^ (t + bexp t j') := Nat.pow_le_pow_right (by norm_num) (by omega)

lemma Pset_disjoint (t : ℕ) (ht : 1 ≤ t) {j j' : ℕ} (h : j ≠ j') :
    Disjoint (Pset t j) (Pset t j') := by
  rw [Finset.disjoint_left]
  intro p hp hp'
  simp only [Pset, Finset.mem_filter, Finset.mem_Ioc] at hp hp'
  rcases Nat.lt_or_gt_of_ne h with h | h
  · have := four_Y_le t ht h; omega
  · have := four_Y_le t ht h; omega

lemma mem_Tunion {t : ℕ} {T : Fin (J t) → Finset ℕ} (hT : T ∈ Tset t) {p : ℕ}
    (hp : p ∈ Tunion t T) : ∃ j : Fin (J t), p ∈ Pset t j := by
  simp only [Tunion, Finset.mem_biUnion] at hp
  obtain ⟨j, -, hj⟩ := hp
  have := (Fintype.mem_piFinset.1 hT) j
  exact ⟨j, (Finset.mem_powersetCard.1 this).1 hj⟩

lemma prime_of_Tunion {t : ℕ} {T : Fin (J t) → Finset ℕ} (hT : T ∈ Tset t) {p : ℕ}
    (hp : p ∈ Tunion t T) : p.Prime := by
  obtain ⟨j, hj⟩ := mem_Tunion hT hp
  exact (Finset.mem_filter.1 hj).2

lemma big_of_Tunion {t : ℕ} (ht : 1 ≤ t) {T : Fin (J t) → Finset ℕ} (hT : T ∈ Tset t) {p : ℕ}
    (hp : p ∈ Tunion t T) : hh t < p := by
  obtain ⟨j, hj⟩ := mem_Tunion hT hp
  have h1 := (Finset.mem_Ioc.1 (Finset.mem_filter.1 hj).1).1
  have h2 : 2 ^ t ≤ Y t j := by unfold Y; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have := hh_lt t ht
  omega

lemma card_Tunion {t : ℕ} (ht : 1 ≤ t) {T : Fin (J t) → Finset ℕ} (hT : T ∈ Tset t) :
    (Tunion t T).card = M t := by
  unfold Tunion
  rw [Finset.card_biUnion]
  · have : ∀ j ∈ (Finset.univ : Finset (Fin (J t))), (T j).card = m t := by
      intro j _
      exact (Finset.mem_powersetCard.1 ((Fintype.mem_piFinset.1 hT) j)).2
    rw [Finset.sum_congr rfl this]
    simp [M]
  · intro j _ j' _ hjj'
    have h1 := (Finset.mem_powersetCard.1 ((Fintype.mem_piFinset.1 hT) j)).1
    have h2 := (Finset.mem_powersetCard.1 ((Fintype.mem_piFinset.1 hT) j')).1
    exact Finset.disjoint_of_subset_left h1 (Finset.disjoint_of_subset_right h2
      (Pset_disjoint t ht (fun h => hjj' (Fin.ext h))))

/-- A prime larger than `h` divides at most one of `n+1, …, n+h`. -/
lemma unique_div {p n h i i' : ℕ} (hp : h < p) (hi : i ∈ Icc 1 h) (hi' : i' ∈ Icc 1 h)
    (d : p ∣ n + i) (d' : p ∣ n + i') : i = i' := by
  rw [Finset.mem_Icc] at hi hi'
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have : p ∣ (n + i') - (n + i) := Nat.dvd_sub d' d
    have e : (n + i') - (n + i) = i' - i := by omega
    rw [e] at this
    have := Nat.le_of_dvd (by omega) this
    omega
  · have : p ∣ (n + i) - (n + i') := Nat.dvd_sub d d'
    have e : (n + i) - (n + i') = i - i' := by omega
    rw [e] at this
    have := Nat.le_of_dvd (by omega) this
    omega

end Erdos452
