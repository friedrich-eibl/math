import Erdos452.F5
import Erdos452.S2
/-! # The ratio bound `κ(A ∪ B) · 2^{b_j |B|} ≤ κ(A)` -/
open Real Finset
namespace Erdos452

lemma desc_ratio (m P r : ℕ) (hmP : m ≤ P) :
    m.descFactorial r * P ^ r ≤ P.descFactorial r * m ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
    have h1 : (m - r) * P ≤ (P - r) * m := by
      rcases le_or_gt r m with h | h
      · have : (m - r) * P + r * P = m * P := by rw [← add_mul]; congr 1; omega
        have : (P - r) * m + r * m = P * m := by rw [← add_mul]; congr 1; omega
        nlinarith
      · rw [Nat.sub_eq_zero_of_le h.le]; simp
    calc (m - r) * m.descFactorial r * (P ^ r * P) = ((m - r) * P) * (m.descFactorial r * P ^ r) := by ring
      _ ≤ ((P - r) * m) * (P.descFactorial r * m ^ r) := Nat.mul_le_mul h1 ih
      _ = (P - r) * P.descFactorial r * (m ^ r * m) := by ring

lemma choose_ratio (m P r : ℕ) (hmP : m ≤ P) : m.choose r * P ^ r ≤ P.choose r * m ^ r := by
  have h := desc_ratio m P r hmP
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at h
  have hf : 0 < r.factorial := Nat.factorial_pos r
  have : r.factorial * (m.choose r * P ^ r) ≤ r.factorial * (P.choose r * m ^ r) := by
    calc _ = r.factorial * m.choose r * P ^ r := by ring
      _ ≤ r.factorial * P.choose r * m ^ r := h
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left this hf

lemma card_supersets_le (P X : Finset ℕ) (hX : X ⊆ P) (m : ℕ) (hXm : X.card ≤ m) :
    ((P.powersetCard m).filter (X ⊆ ·)).card ≤ (P.card - X.card).choose (m - X.card) := by
  have : (P.powersetCard m).filter (X ⊆ ·) ⊆ ((P \ X).powersetCard (m - X.card)).image (· ∪ X) := by
    intro T hT
    obtain ⟨hT1, hXT⟩ := Finset.mem_filter.1 hT
    obtain ⟨hTP, hTc⟩ := Finset.mem_powersetCard.1 hT1
    refine Finset.mem_image.2 ⟨T \ X, Finset.mem_powersetCard.2 ⟨Finset.sdiff_subset_sdiff hTP le_rfl, ?_⟩,
      Finset.sdiff_union_of_subset hXT⟩
    rw [Finset.card_sdiff_of_subset hXT, hTc]
  refine le_trans (Finset.card_le_card this) (le_trans Finset.card_image_le ?_)
  rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hX]

lemma card_supersets_zero (P X : Finset ℕ) (m : ℕ) (hXm : m < X.card) :
    ((P.powersetCard m).filter (X ⊆ ·)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro T hT hXT
  have := Finset.card_le_card hXT
  rw [(Finset.mem_powersetCard.1 hT).2] at this; omega

/-- Superset count times `2^{b|X|}` is at most `C(P,m)` when `m 2^b ≤ |P|`. -/
lemma supersets_mul_pow_le (P X : Finset ℕ) (hX : X ⊆ P) (m b : ℕ) (hm : m * 2 ^ b ≤ P.card) :
    ((P.powersetCard m).filter (X ⊆ ·)).card * 2 ^ (b * X.card) ≤ P.card.choose m := by
  rcases le_or_gt X.card m with hXm | hXm
  · set r := X.card
    set n := P.card
    have hmn : m ≤ n := le_trans (Nat.le_mul_of_pos_right _ (by positivity)) hm
    have h1 := card_supersets_le P X hX m hXm
    have h2 := choose_ratio m n r hmn
    have h3 := Nat.choose_mul (n := n) (k := m) (s := r) hXm
    -- C(n-r, m-r) * n^r ≤ C(n,m) * m^r
    have hpos : 0 < n.choose r := Nat.choose_pos (le_trans hXm hmn)
    have h4 : (n - r).choose (m - r) * n ^ r ≤ n.choose m * m ^ r := by
      have : n.choose r * ((n - r).choose (m - r) * n ^ r) ≤ n.choose r * (n.choose m * m ^ r) := by
        calc n.choose r * ((n - r).choose (m - r) * n ^ r) = n.choose m * (m.choose r * n ^ r) := by
              rw [← mul_assoc, ← h3]; ring
          _ ≤ n.choose m * (n.choose r * m ^ r) := Nat.mul_le_mul_left _ h2
          _ = n.choose r * (n.choose m * m ^ r) := by ring
      exact Nat.le_of_mul_le_mul_left this hpos
    have h5 : (m * 2 ^ b) ^ r ≤ n ^ r := Nat.pow_le_pow_left hm r
    have hnr : 0 < n ^ r := by
      rcases Nat.eq_zero_or_pos r with h | h
      · rw [h]; simp
      · exact pow_pos (by omega) _
    have : ((P.powersetCard m).filter (X ⊆ ·)).card * 2 ^ (b * r) * n ^ r ≤ n.choose m * n ^ r := by
      calc ((P.powersetCard m).filter (X ⊆ ·)).card * 2 ^ (b * r) * n ^ r
          ≤ (n - r).choose (m - r) * 2 ^ (b * r) * n ^ r := by gcongr
        _ = ((n - r).choose (m - r) * n ^ r) * 2 ^ (b * r) := by ring
        _ ≤ (n.choose m * m ^ r) * 2 ^ (b * r) := by gcongr
        _ = n.choose m * (m * 2 ^ b) ^ r := by rw [mul_pow, ← pow_mul, mul_comm b r]; ring
        _ ≤ n.choose m * n ^ r := Nat.mul_le_mul_left _ h5
    exact Nat.le_of_mul_le_mul_right this hnr
  · rw [card_supersets_zero P X m hXm]; simp

end Erdos452
