import Erdos452.F10
/-! # Spacing of frequencies and exponential sums over the starting points -/
open Real Finset Complex
namespace Erdos452

lemma dZ_nonneg (u : ℝ) : 0 ≤ dZ u := abs_nonneg _

lemma dZ_le_sub_int (u : ℝ) (z : ℤ) : dZ u ≤ |u - z| := round_le u z

lemma dZ_add_le (u v : ℝ) : dZ (u + v) ≤ dZ u + dZ v := by
  calc dZ (u + v) ≤ |(u + v) - ((round u + round v : ℤ) : ℝ)| := dZ_le_sub_int _ _
    _ = |(u - round u) + (v - round v)| := by push_cast; ring_nf
    _ ≤ dZ u + dZ v := abs_add_le _ _

lemma dZ_neg (u : ℝ) : dZ (-u) = dZ u := by
  apply le_antisymm
  · calc dZ (-u) ≤ |-u - ((-round u : ℤ) : ℝ)| := dZ_le_sub_int _ _
      _ = dZ u := by unfold dZ; push_cast; rw [← abs_neg]; ring_nf
  · calc dZ u ≤ |u - ((-round (-u) : ℤ) : ℝ)| := dZ_le_sub_int _ _
      _ = dZ (-u) := by unfold dZ; push_cast; rw [← abs_neg]; ring_nf

lemma dZ_sub_le (u v : ℝ) : dZ (u - v) ≤ dZ u + dZ v := by
  rw [sub_eq_add_neg]; exact (dZ_add_le u (-v)).trans (by rw [dZ_neg])

/-- Spacing: if the points `θ_i` are `2ε`-separated modulo one, then at most one of
`v + θ_i` lies within `ε` of an integer. -/
lemma spacing {ι : Type*} [DecidableEq ι] (I : Finset ι) (θ : ι → ℝ) (ε : ℝ)
    (hsep : ∀ i ∈ I, ∀ k ∈ I, i ≠ k → 2 * ε ≤ dZ (θ i - θ k)) (v : ℝ) (g : ι → ℝ) (K : ℝ)
    (hg1 : ∀ i ∈ I, g i ≤ 1) (hgK : ∀ i ∈ I, ε ≤ dZ (v + θ i) → g i ≤ K) (hK0 : 0 ≤ K) :
    ∑ i ∈ I, g i ≤ 1 + I.card * K := by
  classical
  set B := I.filter (fun i => dZ (v + θ i) < ε)
  have hB : B.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro i hi k hk
    by_contra hne
    simp only [B, Finset.mem_filter] at hi hk
    have h1 := hsep i hi.1 k hk.1 hne
    have h2 : dZ (θ i - θ k) ≤ dZ (v + θ i) + dZ (v + θ k) := by
      have := dZ_sub_le (v + θ i) (v + θ k)
      rwa [show v + θ i - (v + θ k) = θ i - θ k by ring] at this
    linarith [hi.2, hk.2]
  rw [← Finset.sum_filter_add_sum_filter_not I (fun i => dZ (v + θ i) < ε)]
  have hK : ∀ i ∈ I.filter (fun i => ¬ dZ (v + θ i) < ε), g i ≤ K := by
    intro i hi; simp only [Finset.mem_filter, not_lt] at hi; exact hgK i hi.1 hi.2
  have s1 : ∑ i ∈ B, g i ≤ 1 := by
    calc ∑ i ∈ B, g i ≤ ∑ i ∈ B, (1 : ℝ) :=
          Finset.sum_le_sum (fun i hi => hg1 i (Finset.mem_filter.1 hi).1)
      _ = B.card := by simp
      _ ≤ 1 := by exact_mod_cast hB
  have s2 : ∑ i ∈ I.filter (fun i => ¬ dZ (v + θ i) < ε), g i ≤ I.card * K := by
    calc _ ≤ ∑ i ∈ I.filter (fun i => ¬ dZ (v + θ i) < ε), K := Finset.sum_le_sum hK
      _ = (I.filter (fun i => ¬ dZ (v + θ i) < ε)).card * K := by simp
      _ ≤ I.card * K := by
          apply mul_le_mul_of_nonneg_right _ hK0
          exact_mod_cast Finset.card_filter_le _ _
  linarith

lemma Nset_Ico (x : ℝ) (hx : 0 ≤ x) (h : ℕ) :
    Nset x h = Ico (⌈x⌉₊ - 1) (⌊2 * x⌋₊ + 1 - h) := by
  ext n
  simp only [Nset, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  have e1 : x ≤ (n : ℝ) + 1 ↔ ⌈x⌉₊ ≤ n + 1 := by
    rw [Nat.ceil_le]; push_cast; rfl
  have e2 : (n : ℝ) + h ≤ 2 * x ↔ n + h ≤ ⌊2 * x⌋₊ := by
    rw [Nat.le_floor_iff (by linarith)]; push_cast; rfl
  rw [e1, e2]
  omega

lemma SN_le_card (N : Finset ℕ) (u : ℝ) : ‖∑ n ∈ N, e (n * u)‖ ≤ N.card := by
  calc ‖∑ n ∈ N, e (n * u)‖ ≤ ∑ n ∈ N, ‖e (n * u)‖ := norm_sum_le _ _
    _ = N.card := by simp [norm_e]

lemma SN_le_dZ (x : ℝ) (hx : 0 ≤ x) (h : ℕ) (u : ℝ) (hu : 0 < dZ u) :
    ‖∑ n ∈ Nset x h, e (n * u)‖ ≤ 1 / (2 * dZ u) := by
  rw [Nset_Ico x hx h]
  set a := ⌈x⌉₊ - 1
  set b := ⌊2 * x⌋₊ + 1 - h
  have : Ico a b = Ico a (a + (b - a)) := by
    ext n; simp only [Finset.mem_Ico]; omega
  rw [this, geom_bound_shift]
  exact geom_bound u _ hu

end Erdos452
