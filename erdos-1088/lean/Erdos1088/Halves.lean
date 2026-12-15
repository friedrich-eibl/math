import Erdos1088.Basic

/-!
# Block sums, means, variances, halves; the bilinear bound (1)
-/

open Finset

namespace Erdos1088

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- sum of the entries of `A` over `I × J` -/
def bsum (A : α → β → ℝ) (I : Finset α) (J : Finset β) : ℝ := ∑ i ∈ I, ∑ j ∈ J, A i j

/-- mean of the entries over `I × J` -/
noncomputable def mean (A : α → β → ℝ) (I : Finset α) (J : Finset β) : ℝ :=
  bsum A I J / ((I.card : ℝ) * J.card)

/-- population variance over `I × J` -/
noncomputable def var (A : α → β → ℝ) (I : Finset α) (J : Finset β) : ℝ :=
  bsum (fun i j => (A i j - mean A I J) ^ 2) I J / ((I.card : ℝ) * J.card)

/-- the bilinear form `xᵀ B y` restricted to `I × J` -/
def bil (B : α → β → ℝ) (I : Finset α) (J : Finset β) (x : α → ℝ) (y : β → ℝ) : ℝ :=
  ∑ i ∈ I, ∑ j ∈ J, B i j * x i * y j

/-- balanced sign vector attached to `T` -/
def sgn (T : Finset α) (i : α) : ℝ := if i ∈ T then 1 else -1

lemma bsum_split_rows (A : α → β → ℝ) {I' I : Finset α} (h : I' ⊆ I) (J : Finset β) :
    bsum A I J = bsum A I' J + bsum A (I \ I') J := by
  unfold bsum; rw [add_comm, Finset.sum_sdiff h]

lemma bsum_split_cols (A : α → β → ℝ) (I : Finset α) {J' J : Finset β} (h : J' ⊆ J) :
    bsum A I J = bsum A I J' + bsum A I (J \ J') := by
  unfold bsum; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [add_comm, Finset.sum_sdiff h]

/-- exchange argument: a subset of size `a` carrying the largest values -/
lemma exists_top (I : Finset α) (x : α → ℝ) (a : ℕ) (ha : a ≤ I.card) :
    ∃ T ⊆ I, T.card = a ∧ ∀ i ∈ T, ∀ j ∈ I, j ∉ T → x j ≤ x i := by
  have hne : (I.powersetCard a).Nonempty := Finset.powersetCard_nonempty.2 ha
  obtain ⟨T, hT, hmax⟩ := Finset.exists_max_image _ (fun T => ∑ i ∈ T, x i) hne
  rw [Finset.mem_powersetCard] at hT
  refine ⟨T, hT.1, hT.2, fun i hi j hj hjT => ?_⟩
  by_contra hlt
  push_neg at hlt
  have hmem : insert j (T.erase i) ∈ I.powersetCard a := by
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.insert_subset hj ((Finset.erase_subset _ _).trans hT.1), ?_⟩
    rw [Finset.card_insert_of_notMem (fun h => hjT (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem hi, hT.2]
    have : 0 < a := by rw [← hT.2]; exact Finset.card_pos.2 ⟨i, hi⟩
    omega
  have h1 := hmax _ hmem
  rw [Finset.sum_insert (fun h => hjT (Finset.mem_of_mem_erase h))] at h1
  have h2 := Finset.add_sum_erase T x hi
  linarith

lemma sum_sgn (I T : Finset α) (hT : T ⊆ I) (h : 2 * T.card = I.card) :
    ∑ i ∈ I, sgn T i = 0 := by
  unfold sgn
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.2 hT]
  have : (I.filter fun i => i ∉ T).card = I.card - T.card := by
    rw [Finset.filter_not, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hT,
      Finset.card_sdiff_of_subset hT]
  rw [this]
  simp only [nsmul_eq_mul, mul_one, mul_neg]
  rw [Nat.cast_sub (Finset.card_le_card hT)]
  have : (I.card : ℝ) = 2 * T.card := by exact_mod_cast h.symm
  rw [this]; ring

lemma abs_sgn_le (T : Finset α) (i : α) : |sgn T i| ≤ 1 := by
  unfold sgn; split_ifs <;> simp

/-- a linear functional on the zero-mean slice of the cube is maximized at a balanced sign vector -/
lemma sorting (I : Finset α) (a : ℕ) (hI : I.card = 2 * a) (c x : α → ℝ)
    (hx : ∀ i ∈ I, |x i| ≤ 1) (hsum : ∑ i ∈ I, x i = 0) :
    ∃ T ⊆ I, 2 * T.card = I.card ∧ ∑ i ∈ I, x i * c i ≤ ∑ i ∈ I, sgn T i * c i := by
  obtain ⟨T, hTI, hTc, htop⟩ := exists_top I c a (by omega)
  refine ⟨T, hTI, by omega, ?_⟩
  rcases Nat.eq_zero_or_pos a with ha | ha
  · subst ha
    have : I = ∅ := Finset.card_eq_zero.1 (by omega)
    subst this; simp
  have hTne : T.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨i0, hi0, hmin⟩ := T.exists_min_image c hTne
  have hsg : ∀ i ∈ I, |c i - c i0| = sgn T i * (c i - c i0) := by
    intro i hi
    unfold sgn
    split_ifs with h
    · rw [one_mul, abs_of_nonneg (by linarith [hmin i h])]
    · rw [abs_of_nonpos (by linarith [htop i0 hi0 i hi h])]; ring
  have h1 : ∑ i ∈ I, x i * c i = ∑ i ∈ I, x i * (c i - c i0) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, zero_mul, sub_zero]
  have h2 : ∑ i ∈ I, x i * (c i - c i0) ≤ ∑ i ∈ I, |c i - c i0| := by
    refine Finset.sum_le_sum fun i hi => ?_
    calc x i * (c i - c i0) ≤ |x i * (c i - c i0)| := le_abs_self _
      _ = |x i| * |c i - c i0| := abs_mul _ _
      _ ≤ 1 * |c i - c i0| := by gcongr; exact hx i hi
      _ = |c i - c i0| := one_mul _
  have h3 : ∑ i ∈ I, |c i - c i0| = ∑ i ∈ I, sgn T i * c i := by
    rw [Finset.sum_congr rfl hsg]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_sgn I T hTI (by omega),
      zero_mul, sub_zero]
  linarith

lemma reduce (J : Finset β) (b : ℕ) (hJ : J.card = 2 * b) (d y : β → ℝ)
    (hy : ∀ j ∈ J, |y j| ≤ 1) :
    ∃ T ⊆ J, 2 * T.card = J.card ∧
      ∑ j ∈ J, y j * d j ≤ |∑ j ∈ J, d j| + 2 * ∑ j ∈ J, sgn T j * d j := by
  rcases J.eq_empty_or_nonempty with hJe | hJne
  · subst hJe; exact ⟨∅, by simp, by simp, by simp⟩
  have hcard : (0 : ℝ) < J.card := by exact_mod_cast Finset.card_pos.2 hJne
  set m := (∑ j ∈ J, y j) / J.card with hm
  have hm1 : |m| ≤ 1 := by
    rw [hm, abs_div, abs_of_pos hcard, div_le_one hcard]
    calc |∑ j ∈ J, y j| ≤ ∑ j ∈ J, |y j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ J, (1 : ℝ) := Finset.sum_le_sum hy
      _ = J.card := by simp
  set y0 : β → ℝ := fun j => (y j - m) / 2
  have hy0 : ∀ j ∈ J, |y0 j| ≤ 1 := by
    intro j hj
    have := hy j hj
    simp only [y0, abs_div, abs_two]
    rw [div_le_one (by norm_num)]
    calc |y j - m| ≤ |y j| + |m| := abs_sub _ _
      _ ≤ 2 := by linarith
  have hs0 : ∑ j ∈ J, y0 j = 0 := by
    simp only [y0, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [hm]; field_simp; ring
  obtain ⟨T, hTJ, hTc, hT⟩ := sorting J b hJ d y0 hy0 hs0
  refine ⟨T, hTJ, hTc, ?_⟩
  have hdecomp : ∑ j ∈ J, y j * d j = m * ∑ j ∈ J, d j + 2 * ∑ j ∈ J, y0 j * d j := by
    simp only [y0, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hmd : m * ∑ j ∈ J, d j ≤ |∑ j ∈ J, d j| := by
    calc m * ∑ j ∈ J, d j ≤ |m * ∑ j ∈ J, d j| := le_abs_self _
      _ = |m| * |∑ j ∈ J, d j| := abs_mul _ _
      _ ≤ 1 * |∑ j ∈ J, d j| := by gcongr
      _ = _ := one_mul _
  linarith

lemma sum_sgn_mul (I T : Finset α) (hT : T ⊆ I) (f : α → ℝ) :
    ∑ i ∈ I, sgn T i * f i = ∑ i ∈ T, f i - ∑ i ∈ I \ T, f i := by
  rw [← Finset.sum_sdiff hT, add_comm]
  have h1 : ∑ i ∈ T, sgn T i * f i = ∑ i ∈ T, f i :=
    Finset.sum_congr rfl fun i hi => by simp [sgn, hi]
  have h2 : ∑ i ∈ I \ T, sgn T i * f i = - ∑ i ∈ I \ T, f i := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i hi => by simp [sgn, (Finset.mem_sdiff.1 hi).2]
  rw [h1, h2]; ring

lemma bil_rows (B : α → β → ℝ) (I : Finset α) (J : Finset β) (x : α → ℝ) (y : β → ℝ) :
    bil B I J x y = ∑ i ∈ I, x i * (∑ j ∈ J, B i j * y j) := by
  unfold bil
  exact Finset.sum_congr rfl fun i _ => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring

lemma bil_cols (B : α → β → ℝ) (I : Finset α) (J : Finset β) (x : α → ℝ) (y : β → ℝ) :
    bil B I J x y = ∑ j ∈ J, y j * (∑ i ∈ I, B i j * x i) := by
  unfold bil
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring

lemma bil_neg_right (B : α → β → ℝ) (I : Finset α) (J : Finset β) (x : α → ℝ) (y : β → ℝ) :
    bil B I J x (fun j => - y j) = - bil B I J x y := by
  unfold bil; simp [Finset.sum_neg_distrib]

lemma bil_neg_left (B : α → β → ℝ) (I : Finset α) (J : Finset β) (x : α → ℝ) (y : β → ℝ) :
    bil B I J (fun i => - x i) y = - bil B I J x y := by
  unfold bil; simp [Finset.sum_neg_distrib]

/-- quadrant decomposition of a sign/sign form -/
lemma bil_sgn_sgn (B : α → β → ℝ) (I : Finset α) (J : Finset β) (T T' : Finset α)
    (U U' : Finset β) (hT : T ⊆ I) (hU : U ⊆ J) (hT' : T' = I \ T) (hU' : U' = J \ U) :
    bil B I J (sgn T) (sgn U) = bsum B T U - bsum B T U' - bsum B T' U + bsum B T' U' := by
  subst hT' hU'
  rw [bil_rows, sum_sgn_mul I T hT]
  have : ∀ i, ∑ j ∈ J, B i j * sgn U j = ∑ j ∈ U, B i j - ∑ j ∈ J \ U, B i j := by
    intro i
    rw [← sum_sgn_mul J U hU]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  simp only [this, Finset.sum_sub_distrib, bsum]
  ring

lemma bil_sgn_one (B : α → β → ℝ) (I : Finset α) (J : Finset β) (T : Finset α) (hT : T ⊆ I) :
    bil B I J (sgn T) (fun _ => 1) = bsum B T J - bsum B (I \ T) J := by
  rw [bil_rows, sum_sgn_mul I T hT]; simp [bsum]

lemma bil_one_sgn (B : α → β → ℝ) (I : Finset α) (J : Finset β) (U : Finset β) (hU : U ⊆ J) :
    bil B I J (fun _ => 1) (sgn U) = bsum B I U - bsum B I (J \ U) := by
  rw [bil_cols, sum_sgn_mul J U hU]
  simp only [mul_one, bsum]
  rw [Finset.sum_comm (s := I) (t := U), Finset.sum_comm (s := I) (t := J \ U)]

lemma bil_one_one (B : α → β → ℝ) (I : Finset α) (J : Finset β) :
    bil B I J (fun _ => 1) (fun _ => 1) = bsum B I J := by
  simp [bil, bsum]

lemma half_compl {γ : Type*} [DecidableEq γ] {T S : Finset γ} (hT : T ⊆ S)
    (h : 2 * T.card = S.card) : (S \ T) ⊆ S ∧ 2 * (S \ T).card = S.card := by
  refine ⟨Finset.sdiff_subset, ?_⟩
  rw [Finset.card_sdiff_of_subset hT]; omega

lemma exists_half {γ : Type*} [DecidableEq γ] (S : Finset γ) (c : ℕ) (h : S.card = 2 * c) :
    ∃ T ⊆ S, 2 * T.card = S.card := by
  obtain ⟨T, hT, hc⟩ := Finset.exists_subset_card_eq (s := S) (n := c) (by omega)
  exact ⟨T, hT, by omega⟩


section bound

variable (B : α → β → ℝ) (I : Finset α) (J : Finset β) (a b : ℕ)
  (hI : I.card = 2 * a) (hJ : J.card = 2 * b) (δ : ℝ)
  (hzero : bsum B I J = 0)
  (hhalf : ∀ I' ⊆ I, ∀ J' ⊆ J, 2 * I'.card = I.card → 2 * J'.card = J.card →
    -(δ * ((I.card : ℝ) * J.card) / 4) ≤ bsum B I' J')
include hI hJ hzero hhalf

lemma quad (T : Finset α) (U : Finset β) (hT : T ⊆ I) (hTc : 2 * T.card = I.card)
    (hU : U ⊆ J) (hUc : 2 * U.card = J.card) :
    bsum B T U + bsum B T (J \ U) + bsum B (I \ T) U + bsum B (I \ T) (J \ U) = 0 ∧
    -(δ * ((I.card : ℝ) * J.card) / 4) ≤ bsum B T U ∧
    -(δ * ((I.card : ℝ) * J.card) / 4) ≤ bsum B T (J \ U) ∧
    -(δ * ((I.card : ℝ) * J.card) / 4) ≤ bsum B (I \ T) U ∧
    -(δ * ((I.card : ℝ) * J.card) / 4) ≤ bsum B (I \ T) (J \ U) := by
  obtain ⟨hT1, hT2⟩ := half_compl hT hTc
  obtain ⟨hU1, hU2⟩ := half_compl hU hUc
  refine ⟨?_, hhalf _ hT _ hU hTc hUc, hhalf _ hT _ hU1 hTc hU2, hhalf _ hT1 _ hU hT2 hUc,
    hhalf _ hT1 _ hU1 hT2 hU2⟩
  rw [← hzero, bsum_split_rows B hT J, bsum_split_cols B T hU, bsum_split_cols B (I \ T) hU]
  ring

lemma bound_ss (T : Finset α) (U : Finset β) (hT : T ⊆ I) (hTc : 2 * T.card = I.card)
    (hU : U ⊆ J) (hUc : 2 * U.card = J.card) :
    |bil B I J (sgn T) (sgn U)| ≤ δ * ((I.card : ℝ) * J.card) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := quad B I J a b hI hJ δ hzero hhalf T U hT hTc hU hUc
  rw [bil_sgn_sgn B I J T (I \ T) U (J \ U) hT hU rfl rfl, abs_le]
  constructor <;> linarith

lemma bound_s1 (T : Finset α) (hT : T ⊆ I) (hTc : 2 * T.card = I.card) :
    |bil B I J (sgn T) (fun _ => 1)| ≤ δ * ((I.card : ℝ) * J.card) := by
  obtain ⟨U, hU, hUc⟩ := exists_half J b hJ
  obtain ⟨h0, h1, h2, h3, h4⟩ := quad B I J a b hI hJ δ hzero hhalf T U hT hTc hU hUc
  rw [bil_sgn_one B I J T hT, bsum_split_cols B T hU, bsum_split_cols B (I \ T) hU, abs_le]
  constructor <;> linarith

lemma bound_1s (U : Finset β) (hU : U ⊆ J) (hUc : 2 * U.card = J.card) :
    |bil B I J (fun _ => 1) (sgn U)| ≤ δ * ((I.card : ℝ) * J.card) := by
  obtain ⟨T, hT, hTc⟩ := exists_half I a hI
  obtain ⟨h0, h1, h2, h3, h4⟩ := quad B I J a b hI hJ δ hzero hhalf T U hT hTc hU hUc
  rw [bil_one_sgn B I J U hU, bsum_split_rows B hT U, bsum_split_rows B hT (J \ U), abs_le]
  constructor <;> linarith

omit hzero hhalf in
lemma bound_zy (z : α → ℝ) (A0 A1 : ℝ) (h0 : |bil B I J z (fun _ => 1)| ≤ A0)
    (h1 : ∀ U ⊆ J, 2 * U.card = J.card → |bil B I J z (sgn U)| ≤ A1)
    (y : β → ℝ) (hy : ∀ j ∈ J, |y j| ≤ 1) : |bil B I J z y| ≤ A0 + 2 * A1 := by
  have key : ∀ y : β → ℝ, (∀ j ∈ J, |y j| ≤ 1) → bil B I J z y ≤ A0 + 2 * A1 := by
    intro y hy
    obtain ⟨U, hU, hUc, hred⟩ := reduce J b hJ (fun j => ∑ i ∈ I, B i j * z i) y hy
    rw [bil_cols]
    have e1 : ∑ j ∈ J, (∑ i ∈ I, B i j * z i) = bil B I J z (fun _ => 1) := by
      rw [bil_cols]; simp
    have e2 : ∑ j ∈ J, sgn U j * (∑ i ∈ I, B i j * z i) = bil B I J z (sgn U) := by
      rw [bil_cols]
    rw [e1, e2] at hred
    have := h1 U hU hUc
    have := le_abs_self (bil B I J z (sgn U))
    linarith
  rw [abs_le]
  constructor
  · have := key (fun j => - y j) (fun j hj => by rw [abs_neg]; exact hy j hj)
    rw [bil_neg_right] at this; linarith
  · exact key y hy

/-- The bilinear bound (1): `|xᵀ B y| ≤ 8 δ |I||J|` on the cube. -/
lemma bil_le (x : α → ℝ) (y : β → ℝ) (hx : ∀ i ∈ I, |x i| ≤ 1) (hy : ∀ j ∈ J, |y j| ≤ 1) :
    bil B I J x y ≤ 8 * δ * ((I.card : ℝ) * J.card) := by
  obtain ⟨T, hT, hTc, hred⟩ := reduce I a hI (fun i => ∑ j ∈ J, B i j * y j) x hx
  rw [bil_rows]
  have e1 : ∑ i ∈ I, (∑ j ∈ J, B i j * y j) = bil B I J (fun _ => 1) y := by
    rw [bil_rows]; simp
  have e2 : ∑ i ∈ I, sgn T i * (∑ j ∈ J, B i j * y j) = bil B I J (sgn T) y := by
    rw [bil_rows]
  rw [e1, e2] at hred
  have b1 : |bil B I J (fun _ => 1) y| ≤ 0 + 2 * (δ * ((I.card : ℝ) * J.card)) := by
    refine bound_zy B I J a b hI hJ _ 0 _ ?_ ?_ y hy
    · rw [bil_one_one, hzero]; simp
    · intro U hU hUc; exact bound_1s B I J a b hI hJ δ hzero hhalf U hU hUc
  have b2 : |bil B I J (sgn T) y| ≤ δ * ((I.card : ℝ) * J.card) +
      2 * (δ * ((I.card : ℝ) * J.card)) := by
    refine bound_zy B I J a b hI hJ _ _ _ ?_ ?_ y hy
    · exact bound_s1 B I J a b hI hJ δ hzero hhalf T hT hTc
    · intro U hU hUc; exact bound_ss B I J a b hI hJ δ hzero hhalf T U hT hTc hU hUc
  have := le_abs_self (bil B I J (sgn T) y)
  have := le_abs_self (bil B I J (fun _ => 1) y)
  nlinarith

end bound

end Erdos1088
