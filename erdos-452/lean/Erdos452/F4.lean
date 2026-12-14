import Erdos452.R3
/-! # Coefficient formula and the first triangle inequality -/
open Real Finset Polynomial
namespace Erdos452

lemma coeff_prod_linear (s : Finset ℕ) (α : ℤ) (β : ℕ → ℤ) (u : ℕ) :
    (∏ p ∈ s, (C α + C (β p) * X)).coeff u
      = ∑ S ∈ s.powerset.filter (fun S => S.card = u), α ^ (s.card - u) * ∏ p ∈ S, β p := by
  have h1 : ∏ p ∈ s, (C α + C (β p) * X) = ∏ p ∈ s, (C (β p) * X + C α) := by
    apply Finset.prod_congr rfl; intro p _; ring
  rw [h1, Finset.prod_add, Polynomial.finsetSum_coeff, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro S hS
  have hS' : S ⊆ s := Finset.mem_powerset.1 hS
  have e1 : (∏ p ∈ S, C (β p) * X) * ∏ p ∈ s \ S, (C α : ℤ[X])
      = C ((∏ p ∈ S, β p) * α ^ (s.card - S.card)) * X ^ S.card := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, Finset.card_sdiff_of_subset hS',
      ← Polynomial.C_pow, ← map_prod, Polynomial.C_mul]
    ring
  rw [e1, Polynomial.coeff_C_mul_X_pow]
  split_ifs with h1 h2 h2
  · subst h2; ring
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rfl

/-- `G_S(n) = ∏_{p ∈ S} (f_p(n) - b)`. -/
def G (h : ℕ) (w : ℕ → ℤ) (S : Finset ℕ) (n : ℕ) : ℤ := ∏ p ∈ S, (f h w p n - bw h w)

lemma coeff_Dpoly (t : ℕ) (ht : 1 ≤ t) (x : ℝ) (w : ℕ → ℤ) (u : ℕ) :
    (Dpoly t x w).coeff u = ∑ T ∈ Tset t, ∑ S ∈ (Tunion t T).powerset.filter (fun S => S.card = u),
      bw (hh t) w ^ (M t - u) * ∑ n ∈ Nset x (hh t), G (hh t) w S n := by
  unfold Dpoly
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.finsetSum_coeff, coeff_prod_linear]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro T hT
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro S _
  rw [card_Tunion ht hT, Finset.mul_sum]; rfl

/-- Triangle inequality: `∑_{u=1}^M |D_u| ≤ ∑_T ∑_{∅ ≠ S ⊆ U(T)} b^{M-|S|} |∑_n G_S(n)|`. -/
lemma sum_abs_coeff_le (t : ℕ) (ht : 1 ≤ t) (x : ℝ) (w : ℕ → ℤ) (hb : 0 ≤ bw (hh t) w) :
    ∑ u ∈ Icc 1 (M t), |(Dpoly t x w).coeff u|
      ≤ ∑ T ∈ Tset t, ∑ S ∈ (Tunion t T).powerset.filter (fun S => S.Nonempty),
          bw (hh t) w ^ (M t - S.card) * |∑ n ∈ Nset x (hh t), G (hh t) w S n| := by
  simp_rw [coeff_Dpoly t ht x w]
  calc ∑ u ∈ Icc 1 (M t), |∑ T ∈ Tset t, ∑ S ∈ (Tunion t T).powerset.filter (fun S => S.card = u),
        bw (hh t) w ^ (M t - u) * ∑ n ∈ Nset x (hh t), G (hh t) w S n|
      ≤ ∑ u ∈ Icc 1 (M t), ∑ T ∈ Tset t, ∑ S ∈ (Tunion t T).powerset.filter (fun S => S.card = u),
        bw (hh t) w ^ (M t - S.card) * |∑ n ∈ Nset x (hh t), G (hh t) w S n| := by
        apply Finset.sum_le_sum; intro u _
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun T _ => ?_)
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun S hS => ?_)
        rw [(Finset.mem_filter.1 hS).2, abs_mul, abs_of_nonneg (pow_nonneg hb _)]
    _ = ∑ T ∈ Tset t, ∑ u ∈ Icc 1 (M t), ∑ S ∈ (Tunion t T).powerset.filter (fun S => S.card = u),
        bw (hh t) w ^ (M t - S.card) * |∑ n ∈ Nset x (hh t), G (hh t) w S n| := Finset.sum_comm
    _ = _ := by
        apply Finset.sum_congr rfl; intro T hT
        rw [← Finset.sum_biUnion]
        · apply Finset.sum_congr _ (fun _ _ => rfl)
          ext S
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset, Finset.mem_Icc]
          constructor
          · rintro ⟨u, ⟨hu1, -⟩, hS, rfl⟩
            exact ⟨hS, Finset.card_pos.1 (by omega)⟩
          · rintro ⟨hS, hne⟩
            refine ⟨S.card, ⟨Finset.card_pos.2 hne, ?_⟩, hS, rfl⟩
            rw [← card_Tunion ht hT]; exact Finset.card_le_card hS
        · intro u _ u' _ huu'
          simp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro S h1 h2
          exact huu' ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)

end Erdos452
