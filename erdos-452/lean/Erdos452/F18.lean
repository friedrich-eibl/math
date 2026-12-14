import Erdos452.F17
/-! # Combining small and large active sets -/
open Real Finset
namespace Erdos452

open Classical

lemma conf_total (t : ℕ) (ht : 1 ≤ t) (x : ℝ) (hx : 0 ≤ x) (w : ℕ → ℤ) (hb : 0 < bw (hh t) w)
    (hw : ∀ i, 0 ≤ w i)
    (Ym : ℕ) (hYm : ∀ p ∈ Pall t, p ≤ Ym) (hYm1 : 1 ≤ Ym) (hP : 1 ≤ (Pall t).card)
    (hN : 0 < (Nset x (hh t)).card)
    (hcount : (2 * m t + 1) * (Pall t).card ^ (2 * m t) * Ym ^ (2 * m t) * Ym ^ (4 * m t)
      ≤ (Nset x (hh t)).card)
    (Φ : ℕ → ℝ) (hΦ : ∀ i : Fin (J t), ∀ p ∈ Pset t i, Lp t w p ≤ Φ i)
    (hsup : ∀ i < J t, m t * 2 ^ bexp t i ≤ (Pset t i).card) (hm : 1 ≤ m t) :
    ∑ S ∈ (Pall t).powerset.filter (fun S => S.Nonempty), (kap t S : ℝ) * Phc t x w S
      ≤ (Ym : ℝ) ^ (m t) * ((Tset t).card *
          ∏ i ∈ (univ : Finset (Fin (J t))).filter (fun i : Fin (J t) => (i : ℕ) < J t),
            (1 + Φ (i : ℕ)) ^ (m t))
        + ∑ j ∈ range (J t), 2 * ((Nset x (hh t)).card : ℝ) / (2 : ℝ) ^ (bexp t j * m t) *
          ((Tset t).card * ∏ i ∈ (univ : Finset (Fin (J t))).filter (fun i : Fin (J t) => (i : ℕ) < j),
            (1 + Φ (i : ℕ)) ^ (m t)) := by
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun S => S.card < m t)]
  apply add_le_add (small_bound t ht x hx w hb Ym hYm hYm1 Φ hΦ)
  refine (large_cover t ht x w hb hm).trans (Finset.sum_le_sum fun j _ => ?_)
  exact large_j t ht x hx w hb hw Ym hYm hYm1 hP hN hcount Φ hΦ hsup j

/-- Products over `Fin J` restricted to `i < j` are products over `range j` (for `j ≤ J`). -/
lemma prod_fin_filter (t j : ℕ) (hj : j ≤ J t) (g : ℕ → ℝ) :
    ∏ i ∈ (univ : Finset (Fin (J t))).filter (fun i : Fin (J t) => (i : ℕ) < j), g i
      = ∏ i ∈ range j, g i := by
  rw [show (∏ i ∈ (univ : Finset (Fin (J t))).filter (fun i : Fin (J t) => (i : ℕ) < j), g i)
      = ∏ i ∈ ((univ : Finset (Fin (J t))).filter (fun i : Fin (J t) => (i : ℕ) < j)).map
          Fin.valEmbedding, g i from (Finset.prod_map _ Fin.valEmbedding g).symm]
  congr 1
  ext i
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
    Finset.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩; exact hk
  · intro hi; exact ⟨⟨i, by omega⟩, hi, rfl⟩

end Erdos452
