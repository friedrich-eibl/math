import Erdos452.F11
import Erdos452.F7
/-! # Separation of frequencies of distinct configurations, and counting -/
open Real Finset
namespace Erdos452

open Classical

lemma theta_extend {B R : Finset ℕ} (hBR : B ⊆ R) {y : ℕ → ℕ} (hy : y ∈ Conf B) :
    theta B y = ∑ p ∈ R, (y p : ℝ) / p := by
  unfold theta
  apply Finset.sum_subset hBR
  intro p _ hp
  rw [(mem_Conf.1 hy).2 p hp]; simp

/-- Distinct configurations have well-separated frequencies. -/
lemma dZ_conf_sep {B B' : Finset ℕ} (hpr : ∀ p ∈ B ∪ B', p.Prime) {y y' : ℕ → ℕ}
    (hy : y ∈ Conf B) (hy' : y' ∈ Conf B') (hne : y ≠ y') :
    1 / ((∏ p ∈ B ∪ B', p : ℕ) : ℝ) ≤ dZ (theta B y - theta B' y') := by
  have e1 := theta_extend (Finset.subset_union_left (s₂ := B')) hy
  have e2 := theta_extend (Finset.subset_union_right (s₁ := B)) hy'
  have : theta B y - theta B' y' = ∑ p ∈ B ∪ B', (((y p : ℤ) - y' p : ℤ) : ℝ) / p := by
    rw [e1, e2, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro p _; push_cast; ring
  rw [this]
  apply dZ_freq_ge _ hpr
  · intro p hp
    have hlt : ∀ (z : ℕ → ℕ) (C : Finset ℕ), z ∈ Conf C → z p < p := by
      intro z C hz
      by_cases hpC : p ∈ C
      · exact (Finset.mem_Ico.1 ((mem_Conf.1 hz).1 p hpC)).2
      · rw [(mem_Conf.1 hz).2 p hpC]; exact (hpr p hp).pos
    have a1 := hlt y B hy
    have a2 := hlt y' B' hy'
    rw [abs_lt]; constructor <;> omega
  · by_contra hall
    push Not at hall
    apply hne; funext p
    by_cases hp : p ∈ B ∪ B'
    · have := hall p hp; omega
    · rw [Finset.mem_union, not_or] at hp
      rw [(mem_Conf.1 hy).2 p hp.1, (mem_Conf.1 hy').2 p hp.2]

/-- A nonempty configuration has frequency away from integers. -/
lemma dZ_conf_ge {S : Finset ℕ} (hpr : ∀ p ∈ S, p.Prime) (hS : S.Nonempty) {a : ℕ → ℕ}
    (ha : a ∈ Conf S) : 1 / ((∏ p ∈ S, p : ℕ) : ℝ) ≤ dZ (theta S a) := by
  have : theta S a = ∑ p ∈ S, ((a p : ℤ) : ℝ) / p := by unfold theta; push_cast; rfl
  rw [this]
  apply dZ_freq_ge _ hpr
  · intro p hp
    have := (Finset.mem_Ico.1 ((mem_Conf.1 ha).1 p hp))
    rw [abs_lt]; constructor <;> omega
  · obtain ⟨p, hp⟩ := hS
    refine ⟨p, hp, ?_⟩
    have := (Finset.mem_Ico.1 ((mem_Conf.1 ha).1 p hp)); omega

lemma card_Conf_le (S : Finset ℕ) : (Conf S).card ≤ ∏ p ∈ S, p := by
  unfold Conf
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_pi]
  apply Finset.prod_le_prod' ; intro p _; simp

lemma prod_le_pow_card (S : Finset ℕ) (Ym : ℕ) (h : ∀ p ∈ S, p ≤ Ym) : ∏ p ∈ S, p ≤ Ym ^ S.card := by
  rw [← Finset.prod_const]; exact Finset.prod_le_prod' h

/-- Subsets of size at most `k` of an `n`-set: at most `(k+1) n^k`. -/
lemma card_small_subsets (P : Finset ℕ) (k : ℕ) (hP : 1 ≤ P.card) :
    (P.powerset.filter (fun B => B.card ≤ k)).card ≤ (k + 1) * P.card ^ k := by
  have hsub : P.powerset.filter (fun B => B.card ≤ k) ⊆ (range (k + 1)).biUnion (fun i => P.powersetCard i) := by
    intro B hB
    simp only [Finset.mem_filter, Finset.mem_powerset] at hB
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
    exact ⟨B.card, by omega, hB.1, rfl⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  calc ∑ i ∈ range (k + 1), (P.powersetCard i).card ≤ ∑ i ∈ range (k + 1), P.card ^ k := by
        apply Finset.sum_le_sum; intro i hi
        rw [Finset.card_powersetCard]
        refine (Nat.choose_le_pow _ _).trans ?_
        exact Nat.pow_le_pow_right hP (by simp at hi; omega)
    _ = (k + 1) * P.card ^ k := by simp

end Erdos452
