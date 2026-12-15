import Erdos1088.Lemma2c

/-!
# Lemma 2: the final statement
-/

open Finset

namespace Erdos1088

noncomputable section

/-- the number of halving steps allowed in Lemma 2 -/
def NL (R0 m : ℕ) : ℕ := 2 ^ 142 * (Nat.sqrt R0 + 1) * (m + 1) ^ 2

lemma sR_le (R0 : ℕ) : sR R0 ≤ (Nat.sqrt R0 + 1 : ℕ) := by
  unfold sR
  rw [Real.sqrt_le_left (by positivity)]
  have := Nat.lt_succ_sqrt R0
  have h : R0 + 1 ≤ (Nat.sqrt R0 + 1) ^ 2 := by nlinarith
  exact_mod_cast h

lemma logb_le_self (N : ℕ) : Real.logb 2 N ≤ N := by
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h; simp
  have : (N : ℝ) ≤ 2 ^ N := by exact_mod_cast (Nat.lt_two_pow_self).le
  calc Real.logb 2 N ≤ Real.logb 2 (2 ^ N) :=
        Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast h) this
    _ = N := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; ring

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- **Lemma 2.** -/
theorem lemma2 (E : Finset ℝ) (h0 : (0:ℝ) ∈ E) (h2 : (2:ℝ) ∈ E) (hE : ∀ e ∈ E, 0 ≤ e)
    (A : α → β → ℝ) (R0 : ℕ) (hA : RankLE A R0) (I0 : Finset α) (J0 : Finset β)
    (hr : ∀ i ∈ I0, ∀ j ∈ J0, 0 ≤ A i j ∧ A i j ≤ 2)
    (hgap : ∀ i ∈ I0, ∀ j ∈ J0, Gap E (1 / (8 * Real.sqrt (R0 + 1))) (A i j))
    (x y : ℕ) (hIc : I0.card = 2 ^ x) (hJc : J0.card = 2 ^ y) :
    ∃ I' ⊆ I0, ∃ J' ⊆ J0, ∃ t : ℕ, t ≤ NL R0 E.card + 1 ∧ t ≤ x ∧ t ≤ y ∧
      I'.card = 2 ^ (x - t) ∧ J'.card = 2 ^ (y - t) ∧
      (x = t ∨ y = t ∨ var A I' J' ≤ epsR R0 ^ 2) := by
  apply iterate E h0 h2 hE A R0 hA I0 J0 hr hgap (NL R0 E.card) I0 J0 x y le_rfl le_rfl hIc hJc
  intro hv
  have hIne : I0.Nonempty := Finset.card_pos.1 (by rw [hIc]; positivity)
  have hJne : J0.Nonempty := Finset.card_pos.1 (by rw [hJc]; positivity)
  obtain ⟨hp0, hp2⟩ := mean_mem A I0 J0 hIne hJne hr
  have hs1 := sR_ge R0
  have hsN := sR_le R0
  have hε := epsR_pos R0
  have hΔ := DeltaR_pos R0
  have hΔε := DeltaR_le R0
  have hc := c0_pos
  have hc1 : c0 ≤ 1 := by unfold c0; rw [div_le_one (by positivity)]; norm_num
  have hc8 : c0 / 8 = 1 / 2 ^ 137 := by unfold c0; ring
  set N1 : ℕ := Nat.sqrt R0 + 1
  set m : ℕ := E.card
  have hN1 : (1:ℝ) ≤ N1 := by simp [N1]
  -- the potential part
  have hq : DeltaR R0 / epsR R0 ≤ 1 := by rw [div_le_one hε]; exact hΔε
  have hq0 : 0 ≤ DeltaR R0 / epsR R0 := by positivity
  have hF : Fp E (epsR R0) (DeltaR R0) (mean A I0 J0) ≤ 11 * ((m : ℝ) + 1) ^ 2 := by
    refine (Fp_mono E _ _ hp2 hΔ).trans ((Fp_two h0 h2 hE hε hΔ).trans ?_)
    have hm0 : (0:ℝ) ≤ m := by positivity
    nlinarith
  -- the logarithmic part
  have hlog : Real.logb 2 (var A I0 J0 / epsR R0 ^ 2) ≤ 6 + 2 * N1 := by
    have hv1 := var_le_one A I0 J0 hIne hJne hr
    have hvpos : 0 < var A I0 J0 := lt_of_le_of_lt (sq_nonneg _) hv
    have heps : epsR R0 ^ 2 = 1 / (64 * sR R0 ^ 2) := by unfold epsR; field_simp; ring
    calc Real.logb 2 (var A I0 J0 / epsR R0 ^ 2) ≤ Real.logb 2 (2 ^ 6 * (N1 : ℝ) ^ 2) := by
          apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
          rw [heps, div_div_eq_mul_div, div_one]
          have : sR R0 ^ 2 ≤ (N1 : ℝ) ^ 2 := by nlinarith
          nlinarith
      _ = 6 + 2 * Real.logb 2 N1 := by
          rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
            Real.logb_self_eq_one (by norm_num)]
          ring
      _ ≤ 6 + 2 * N1 := by linarith [logb_le_self N1]
  have key : ((NL R0 E.card : ℕ) : ℝ) * (1 / 2 ^ 137) = 32 * N1 * ((m : ℝ) + 1) ^ 2 := by
    simp only [NL, N1, m]; push_cast; ring
  unfold Phi
  rw [hc8, key]
  have h1 : sR R0 * Fp E (epsR R0) (DeltaR R0) (mean A I0 J0) ≤ N1 * (11 * ((m : ℝ) + 1) ^ 2) :=
    mul_le_mul hsN hF (Fp_nonneg _ _ _ _ hΔ) (by positivity)
  have h2' : c0 / 16 * Real.logb 2 (var A I0 J0 / epsR R0 ^ 2) ≤ 6 + 2 * N1 := by
    have hlog0 : 0 ≤ Real.logb 2 (var A I0 J0 / epsR R0 ^ 2) := by
      apply Real.logb_nonneg (by norm_num)
      rw [le_div_iff₀ (by positivity)]; linarith
    calc c0 / 16 * Real.logb 2 (var A I0 J0 / epsR R0 ^ 2) ≤
        1 * Real.logb 2 (var A I0 J0 / epsR R0 ^ 2) := by
          apply mul_le_mul_of_nonneg_right _ hlog0; linarith
      _ ≤ 6 + 2 * N1 := by linarith
  have hm1 : (1:ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by nlinarith [(by positivity : (0:ℝ) ≤ m)]
  nlinarith

end

end Erdos1088
