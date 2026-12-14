import Erdos452.R1
open Real Finset
namespace Erdos452

lemma f_marked (h p n i₀ : ℕ) (hp : h < p) (hi₀ : i₀ ∈ Icc 1 h) :
    f h (marked i₀) p n = f h unmarked p n * (if p ∣ n + i₀ then 1 else 4) := by
  unfold f
  by_cases hex : ∃ i ∈ Icc 1 h, p ∣ n + i
  · obtain ⟨i, hi, hd⟩ := hex
    have key : ∀ w : ℕ → ℤ, (∑ k ∈ Icc 1 h, if p ∣ n + k then w k else 0) = w i := by
      intro w
      rw [Finset.sum_eq_single i]
      · simp [hd]
      · intro k hk hki
        have : ¬ p ∣ n + k := fun hdk => hki (unique_div hp hk hi hdk hd)
        simp [this]
      · intro h'; exact absurd hi h'
    rw [key, key]
    by_cases hii : i = i₀
    · subst hii; simp [marked, unmarked, hd]
    · have : ¬ p ∣ n + i₀ := fun h0 => hii (unique_div hp hi hi₀ hd h0)
      simp [marked, unmarked, hii, this]
  · push Not at hex
    have z : ∀ w : ℕ → ℤ, (∑ k ∈ Icc 1 h, if p ∣ n + k then w k else 0) = 0 := by
      intro w
      apply Finset.sum_eq_zero
      intro k hk; simp [hex k hk]
    rw [z, z]; simp

lemma f_unmarked_nonneg (h p n : ℕ) : 0 ≤ f h unmarked p n := by
  unfold f
  apply mul_nonneg (by positivity)
  apply Finset.sum_nonneg
  intro k _; split_ifs <;> simp [unmarked]

lemma prod_marked (h n i₀ : ℕ) (hi₀ : i₀ ∈ Icc 1 h) (U : Finset ℕ) (hU : ∀ p ∈ U, h < p) :
    ∏ p ∈ U, f h (marked i₀) p n
      = (∏ p ∈ U, f h unmarked p n) * 4 ^ (U.filter (fun p => ¬ p ∣ n + i₀)).card := by
  rw [Finset.prod_congr rfl (fun p hp => f_marked h p n i₀ (hU p hp) hi₀),
    Finset.prod_mul_distrib, Finset.prod_ite]
  simp

lemma bw_unmarked (h : ℕ) : bw h unmarked = h := by
  simp [bw, unmarked]

lemma bw_marked (h i₀ : ℕ) (hi₀ : i₀ ∈ Icc 1 h) : bw h (marked i₀) = 4 * h - 3 := by
  unfold bw marked
  rw [Finset.sum_ite]
  have h1 : (Icc 1 h).filter (fun i => i = i₀) = {i₀} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨-, rfl⟩; rfl
    · rintro rfl; exact ⟨hi₀, rfl⟩
  have h2 : ((Icc 1 h).filter (fun i => ¬ i = i₀)).card = h - 1 := by
    have := Finset.card_filter_add_card_filter_not (s := Icc 1 h) (fun i => i = i₀)
    rw [h1] at this; simp at this; omega
  rw [h1]; simp [h2]
  have : 1 ≤ h := by simp at hi₀; omega
  push_cast [Nat.cast_sub this]; ring

end Erdos452
