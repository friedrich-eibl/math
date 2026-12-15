import Erdos1088.Groth

/-!
# Lemma 1: a halving step for a real matrix
-/

open Finset

namespace Erdos1088

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Orthonormal factorization of a low-rank matrix. -/
lemma orth_factor (B : α → β → ℝ) (R : ℕ) (hB : RankLE B R) (I : Finset α) (J : Finset β) :
    ∃ (m : ℕ) (U : α → Fin m → ℝ) (V : β → Fin m → ℝ),
      (∀ i ∈ I, ∀ j ∈ J, B i j = ∑ k, U i k * V j k) ∧
      ∑ i ∈ I, ∑ k, U i k ^ 2 ≤ R ∧
      ∑ j ∈ J, ∑ k, V j k ^ 2 = ∑ i ∈ I, ∑ j ∈ J, B i j ^ 2 := by
  obtain ⟨f, g, hfg⟩ := hB
  let E := EuclideanSpace ℝ I
  let fv : Fin R → E := fun k => WithLp.toLp 2 (fun i : I => f k i)
  let W : Submodule ℝ E := Submodule.span ℝ (Set.range fv)
  let col : β → E := fun j => WithLp.toLp 2 (fun i : I => B i j)
  have hcol : ∀ j, col j ∈ W := by
    intro j
    have : col j = ∑ k, g k j • fv k := by
      ext i
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      simp only [col, fv, hfg]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [PiLp.smul_apply]
      simp [mul_comm]
    rw [this]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  let e := stdOrthonormalBasis ℝ W
  set m := Module.finrank ℝ W
  have hm : m ≤ R := (finrank_range_le_card fv).trans (by simp)
  have hcoord : ∀ (x : E) (i : I), x i = x.ofLp i := fun x i => rfl
  refine ⟨m, fun i k => if hi : i ∈ I then ((e k : W) : E) ⟨i, hi⟩ else 0,
    fun j k => inner ℝ ((e k : W) : E) (col j), ?_, ?_, ?_⟩
  · intro i hi j _
    have h1 := e.sum_repr' ⟨col j, hcol j⟩
    have h2 : ((∑ k, inner ℝ (e k) (⟨col j, hcol j⟩ : W) • e k : W) : E) ⟨i, hi⟩ =
        (col j) ⟨i, hi⟩ := by rw [h1]
    rw [Submodule.coe_sum] at h2
    simp only [Submodule.coe_smul, Submodule.coe_inner] at h2
    have h3 : (col j) ⟨i, hi⟩ = B i j := rfl
    rw [← h3, ← h2, WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [PiLp.smul_apply]
    simp [dif_pos hi, mul_comm]
  · have : ∑ i ∈ I, ∑ k, (if hi : i ∈ I then ((e k : W) : E) ⟨i, hi⟩ else 0) ^ 2 =
        ∑ k : Fin m, ‖((e k : W) : E)‖ ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_coe_sort I]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [i.2]
    rw [this]
    have h1 : ∀ k, ‖((e k : W) : E)‖ = 1 := fun k => by
      rw [Submodule.norm_coe]; exact e.orthonormal.1 k
    simp only [h1, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    try exact_mod_cast hm
  · rw [Finset.sum_comm (s := I)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 := e.sum_inner_mul_inner ⟨col j, hcol j⟩ ⟨col j, hcol j⟩
    have h2 : ∑ i ∈ I, B i j ^ 2 = ‖col j‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_coe_sort I]
    rw [h2, ← real_inner_self_eq_norm_sq]
    simp only [Submodule.coe_inner] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only
    rw [sq, real_inner_comm (col j) ((e k : W) : E)]

lemma bsum_sub_const (A : α → β → ℝ) (I : Finset α) (J : Finset β) (p : ℝ) :
    bsum (fun i j => A i j - p) I J = bsum A I J - p * ((I.card : ℝ) * J.card) := by
  unfold bsum
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  ring

lemma var_le_msq (A : α → β → ℝ) (I : Finset α) (J : Finset β) (c : ℝ) :
    var A I J ≤ bsum (fun i j => (A i j - c) ^ 2) I J / ((I.card : ℝ) * J.card) := by
  unfold var
  rcases eq_or_lt_of_le (show (0:ℝ) ≤ (I.card : ℝ) * J.card by positivity) with h | h
  · rw [← h]; simp
  apply div_le_div_of_nonneg_right _ h.le
  set m := mean A I J
  have hm : bsum (fun i j => A i j - m) I J = 0 := by
    rw [bsum_sub_const]
    simp only [m, mean]
    rw [div_mul_cancel₀ _ h.ne']
    ring
  have : bsum (fun i j => (A i j - c) ^ 2) I J = bsum (fun i j => (A i j - m) ^ 2) I J +
      2 * (m - c) * bsum (fun i j => A i j - m) I J + (I.card : ℝ) * J.card * (m - c) ^ 2 := by
    unfold bsum
    have e1 : (I.card : ℝ) * J.card * (m - c) ^ 2 = ∑ i ∈ I, ∑ j ∈ J, (m - c) ^ 2 := by
      simp [Finset.sum_const]; ring
    rw [e1, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [this, hm]
  nlinarith [sq_nonneg (m - c)]

lemma bsum_mean (A : α → β → ℝ) (I : Finset α) (J : Finset β) (hI : I.Nonempty)
    (hJ : J.Nonempty) : bsum A I J = mean A I J * ((I.card : ℝ) * J.card) := by
  unfold mean
  have : (0:ℝ) < (I.card : ℝ) * J.card := by
    have := Finset.card_pos.2 hI; have := Finset.card_pos.2 hJ; positivity
  field_simp

lemma card_pos_of {γ : Type*} (I : Finset γ) (a : ℕ) (h1 : 1 ≤ a) (hI : I.card = 2 * a) :
    (0:ℝ) < I.card := by
  have : 0 < I.card := by omega
  exact_mod_cast this

section lemma1

variable (A : α → β → ℝ) (R0 : ℕ) (hA : RankLE A R0) (I : Finset α) (J : Finset β)
  (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hI : I.card = 2 * a) (hJ : J.card = 2 * b)
include hI hJ ha hb

omit ha hb hI hJ in
lemma half_nonempty {γ : Type*} [DecidableEq γ] {S T : Finset γ} (c : ℕ) (hc : 1 ≤ c)
    (hS : S.card = 2 * c) (hT : 2 * T.card = S.card) : T.Nonempty :=
  Finset.card_pos.1 (by omega)

/-- the mean bounds for halves, given the lower bound `δ` -/
lemma half_bounds (δ : ℝ)
    (hδ : ∀ I' ⊆ I, ∀ J' ⊆ J, 2 * I'.card = I.card → 2 * J'.card = J.card →
      mean A I J - δ ≤ mean A I' J')
    (I' : Finset α) (hI' : I' ⊆ I) (J' : Finset β) (hJ' : J' ⊆ J)
    (hI'c : 2 * I'.card = I.card) (hJ'c : 2 * J'.card = J.card) :
    mean A I' J' ≤ mean A I J + 3 * δ ∧ var A I' J' ≤ 4 * var A I J ∧ 0 ≤ δ := by
  set p := mean A I J
  set B : α → β → ℝ := fun i j => A i j - p
  have hNpos : (0:ℝ) < (I.card : ℝ) * J.card :=
    mul_pos (card_pos_of I a ha hI) (card_pos_of J b hb hJ)
  have hzero : bsum B I J = 0 := by
    simp only [B]; rw [bsum_sub_const, bsum_mean A I J (Finset.card_pos.1 (by omega))
      (Finset.card_pos.1 (by omega))]; ring
  have hhalf : ∀ I'' ⊆ I, ∀ J'' ⊆ J, 2 * I''.card = I.card → 2 * J''.card = J.card →
      -(δ * ((I.card : ℝ) * J.card) / 4) ≤ bsum B I'' J'' := by
    intro I'' hI'' J'' hJ'' h1 h2
    have := hδ I'' hI'' J'' hJ'' h1 h2
    simp only [B]
    rw [bsum_sub_const, bsum_mean A I'' J'' (half_nonempty a ha hI h1) (half_nonempty b hb hJ h2)]
    have e : (I''.card : ℝ) * J''.card = (I.card : ℝ) * J.card / 4 := by
      have : (I.card : ℝ) = 2 * I''.card := by exact_mod_cast h1.symm
      have : (J.card : ℝ) = 2 * J''.card := by exact_mod_cast h2.symm
      rw [this, ‹(I.card : ℝ) = _›]; ring
    rw [e]; nlinarith
  obtain ⟨h0, h1, h2, h3, h4⟩ := quad B I J a b hI hJ δ hzero hhalf I' J' hI' hI'c hJ' hJ'c
  have e : (I'.card : ℝ) * J'.card = (I.card : ℝ) * J.card / 4 := by
    have h1 : (I.card : ℝ) = 2 * I'.card := by exact_mod_cast hI'c.symm
    have h2 : (J.card : ℝ) = 2 * J'.card := by exact_mod_cast hJ'c.symm
    rw [h1, h2]; ring
  have hδ0 : 0 ≤ δ := by nlinarith
  refine ⟨?_, ?_, hδ0⟩
  · have hb' : bsum B I' J' ≤ 3 * δ * ((I.card : ℝ) * J.card) / 4 := by linarith
    have : bsum B I' J' = (mean A I' J' - p) * ((I.card : ℝ) * J.card / 4) := by
      simp only [B]; rw [bsum_sub_const, bsum_mean A I' J' (half_nonempty a ha hI hI'c)
        (half_nonempty b hb hJ hJ'c), e]; ring
    rw [this] at hb'
    have h4pos : (0:ℝ) < (I.card : ℝ) * J.card / 4 := by positivity
    nlinarith
  · calc var A I' J' ≤ bsum (fun i j => (A i j - p) ^ 2) I' J' / ((I'.card : ℝ) * J'.card) :=
          var_le_msq A I' J' p
      _ ≤ bsum (fun i j => (A i j - p) ^ 2) I J / ((I.card : ℝ) * J.card / 4) := by
          rw [e]
          apply div_le_div_of_nonneg_right _ (by positivity)
          unfold bsum
          calc ∑ i ∈ I', ∑ j ∈ J', (A i j - p) ^ 2 ≤ ∑ i ∈ I', ∑ j ∈ J, (A i j - p) ^ 2 :=
                Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg hJ'
                  (fun _ _ _ => sq_nonneg _)
            _ ≤ ∑ i ∈ I, ∑ j ∈ J, (A i j - p) ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg hI'
                  (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = 4 * var A I J := by
          show _ = 4 * (bsum (fun i j => (A i j - p) ^ 2) I J / ((I.card : ℝ) * J.card))
          field_simp

include hA in
/-- **Lemma 1.**  There is a half `H₀` on which all entries are within `2√R σ` of the mean, and
whose variance is at most `4096 · 2√R σ · δ`. -/
lemma lemma1 :
    ∃ I0 ⊆ I, ∃ J0 ⊆ J, 2 * I0.card = I.card ∧ 2 * J0.card = J.card ∧
      (∀ i ∈ I0, ∀ j ∈ J0, |A i j - mean A I J| ≤
        2 * Real.sqrt (R0 + 1) * Real.sqrt (var A I J)) ∧
      ∀ δ : ℝ, (∀ I' ⊆ I, ∀ J' ⊆ J, 2 * I'.card = I.card → 2 * J'.card = J.card →
        mean A I J - δ ≤ mean A I' J') →
        var A I0 J0 ≤ 4096 * (2 * Real.sqrt (R0 + 1) * Real.sqrt (var A I J)) * δ := by
  set p := mean A I J
  set v := var A I J
  set B : α → β → ℝ := fun i j => A i j - p
  have hNpos : (0:ℝ) < (I.card : ℝ) * J.card :=
    mul_pos (card_pos_of I a ha hI) (card_pos_of J b hb hJ)
  have hBr : RankLE B (R0 + 1) := hA.sub (rankLE_const p)
  obtain ⟨m, U, V, hUV, hU, hV⟩ := orth_factor B (R0 + 1) hBr I J
  have hBsq : ∑ i ∈ I, ∑ j ∈ J, B i j ^ 2 = (I.card : ℝ) * J.card * v := by
    show _ = (I.card : ℝ) * J.card * (bsum (fun i j => (A i j - p) ^ 2) I J /
      ((I.card : ℝ) * J.card))
    rw [mul_div_cancel₀ _ hNpos.ne']; rfl
  obtain ⟨I0, hI0, hI0c, hI0top⟩ := exists_top I (fun i => -(∑ k, U i k ^ 2)) a (by omega)
  obtain ⟨J0, hJ0, hJ0c, hJ0top⟩ := exists_top J (fun j => -(∑ k, V j k ^ 2)) b (by omega)
  have hUi : ∀ i ∈ I0, (a : ℝ) * ∑ k, U i k ^ 2 ≤ R0 + 1 := by
    intro i hi
    have hcard : (I \ I0).card = a := by rw [Finset.card_sdiff_of_subset hI0]; omega
    calc (a : ℝ) * ∑ k, U i k ^ 2 = ∑ _j ∈ I \ I0, ∑ k, U i k ^ 2 := by simp [hcard]
      _ ≤ ∑ j ∈ I \ I0, ∑ k, U j k ^ 2 := Finset.sum_le_sum fun j hj => by
          have := hI0top i hi j (Finset.mem_sdiff.1 hj).1 (Finset.mem_sdiff.1 hj).2; linarith
      _ ≤ ∑ j ∈ I, ∑ k, U j k ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
          (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ ≤ R0 + 1 := by exact_mod_cast hU
  have hVj : ∀ j ∈ J0, (b : ℝ) * ∑ k, V j k ^ 2 ≤ (I.card : ℝ) * J.card * v := by
    intro j hj
    have hcard : (J \ J0).card = b := by rw [Finset.card_sdiff_of_subset hJ0]; omega
    calc (b : ℝ) * ∑ k, V j k ^ 2 = ∑ _j ∈ J \ J0, ∑ k, V j k ^ 2 := by simp [hcard]
      _ ≤ ∑ j' ∈ J \ J0, ∑ k, V j' k ^ 2 := Finset.sum_le_sum fun j' hj' => by
          have := hJ0top j hj j' (Finset.mem_sdiff.1 hj').1 (Finset.mem_sdiff.1 hj').2; linarith
      _ ≤ ∑ j' ∈ J, ∑ k, V j' k ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
          (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = _ := by rw [hV, hBsq]
  have hapos : (0:ℝ) < a := by exact_mod_cast ha
  have hbpos : (0:ℝ) < b := by exact_mod_cast hb
  have hv0 : 0 ≤ v := by
    simp only [v, var]; apply div_nonneg _ hNpos.le
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  set μ := Real.sqrt ((R0 + 1 : ℝ) / a)
  set ν := Real.sqrt (4 * a * v)
  have hIc : (I.card : ℝ) = 2 * a := by exact_mod_cast hI
  have hJc : (J.card : ℝ) = 2 * b := by exact_mod_cast hJ
  have hUi' : ∀ i ∈ I0, ∑ k, U i k ^ 2 ≤ μ ^ 2 := by
    intro i hi; rw [Real.sq_sqrt (by positivity), le_div_iff₀ hapos]; linarith [hUi i hi]
  have hVj' : ∀ j ∈ J0, ∑ k, V j k ^ 2 ≤ ν ^ 2 := by
    intro j hj; rw [Real.sq_sqrt (by positivity)]
    have := hVj j hj; rw [hIc, hJc] at this
    have : (b : ℝ) * ∑ k, V j k ^ 2 ≤ b * (4 * a * v) := by linarith
    exact le_of_mul_le_mul_left this hbpos
  have hμν : μ * ν = 2 * Real.sqrt (R0 + 1) * Real.sqrt v := by
    simp only [μ, ν]
    rw [← Real.sqrt_mul (by positivity)]
    have : (R0 + 1 : ℝ) / a * (4 * a * v) = (2 * Real.sqrt (R0 + 1) * Real.sqrt v) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hv0]; field_simp; ring
    rw [this, Real.sqrt_sq (by positivity)]
  have hentry : ∀ i ∈ I0, ∀ j ∈ J0, |B i j| ≤ μ * ν := by
    intro i hi j hj
    rw [hUV i (hI0 hi) j (hJ0 hj)]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (U i) (V j)
    have h1 := hUi' i hi
    have h2 := hVj' j hj
    have : (∑ k, U i k * V j k) ^ 2 ≤ (μ * ν) ^ 2 := by
      calc _ ≤ (∑ k, U i k ^ 2) * ∑ k, V j k ^ 2 := hcs
        _ ≤ μ ^ 2 * ν ^ 2 := mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (sq_nonneg _)
        _ = _ := by ring
    exact abs_le_of_sq_le_sq' this (by positivity) |> fun h => abs_le.2 h
  refine ⟨I0, hI0, J0, hJ0, by omega, by omega, fun i hi j hj => ?_, fun δ hδ => ?_⟩
  · rw [← hμν]; exact hentry i hi j hj
  -- variance bound
  have hzero : bsum B I J = 0 := by
    simp only [B]; rw [bsum_sub_const, bsum_mean A I J (Finset.card_pos.1 (by omega))
      (Finset.card_pos.1 (by omega))]; ring
  have hhalf : ∀ I'' ⊆ I, ∀ J'' ⊆ J, 2 * I''.card = I.card → 2 * J''.card = J.card →
      -(δ * ((I.card : ℝ) * J.card) / 4) ≤ bsum B I'' J'' := by
    intro I'' hI'' J'' hJ'' h1 h2
    have := hδ I'' hI'' J'' hJ'' h1 h2
    simp only [B]
    rw [bsum_sub_const, bsum_mean A I'' J'' (half_nonempty a ha hI h1) (half_nonempty b hb hJ h2)]
    have e : (I''.card : ℝ) * J''.card = (I.card : ℝ) * J.card / 4 := by
      have : (I.card : ℝ) = 2 * I''.card := by exact_mod_cast h1.symm
      have : (J.card : ℝ) = 2 * J''.card := by exact_mod_cast h2.symm
      rw [this, ‹(I.card : ℝ) = _›]; ring
    rw [e]; nlinarith
  have hδ0 : 0 ≤ δ := (half_bounds A I J a b ha hb hI hJ δ hδ I0 hI0 J0 hJ0 (by omega)
    (by omega)).2.2
  have e0 : (I0.card : ℝ) * J0.card = (I.card : ℝ) * J.card / 4 := by
    have h1 : (I.card : ℝ) = 2 * I0.card := by exact_mod_cast (show 2 * I0.card = I.card by omega).symm
    have h2 : (J.card : ℝ) = 2 * J0.card := by exact_mod_cast (show 2 * J0.card = J.card by omega).symm
    rw [h1, h2]; ring
  have hsq : ∑ i ∈ I0, ∑ j ∈ J0, B i j ^ 2 ≤ μ * ν * (128 * (8 * δ * ((I.card : ℝ) * J.card))) := by
    rcases eq_or_lt_of_le (show 0 ≤ μ * ν by positivity) with hz | hpos
    · have : ∀ i ∈ I0, ∀ j ∈ J0, B i j = 0 := fun i hi j hj => by
        have := hentry i hi j hj; rw [← hz] at this; exact abs_nonpos_iff.1 this
      rw [← hz, zero_mul]
      exact le_of_eq (Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => by
        rw [this i hi j hj]; simp)
    have hμ : 0 < μ := pos_of_mul_pos_left hpos (by positivity) |> fun h => by
      rcases eq_or_lt_of_le (show 0 ≤ μ by positivity) with h' | h'
      · rw [← h', zero_mul] at hpos; exact absurd hpos (lt_irrefl _)
      · exact h'
    have hν : 0 < ν := by
      rcases eq_or_lt_of_le (show 0 ≤ ν by positivity) with h' | h'
      · rw [← h', mul_zero] at hpos; exact absurd hpos (lt_irrefl _)
      · exact h'
    have hD : ∀ x y, (∀ i ∈ I0, |x i| ≤ 1) → (∀ j ∈ J0, |y j| ≤ 1) →
        bil B I0 J0 x y ≤ 8 * δ * ((I.card : ℝ) * J.card) := by
      intro x y hx hy
      have e : bil B I0 J0 x y = bil B I J (fun i => if i ∈ I0 then x i else 0)
          (fun j => if j ∈ J0 then y j else 0) := by
        unfold bil
        rw [← Finset.sum_subset hI0 (fun i hi hni => by simp [hni])]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [← Finset.sum_subset hJ0 (fun j hj hnj => by simp [hnj])]
        refine Finset.sum_congr rfl fun j hj => ?_
        simp [hi, hj]
      rw [e]
      refine bil_le B I J a b hI hJ δ hzero hhalf _ _ (fun i _ => ?_) (fun j _ => ?_)
      · split_ifs with h; exact hx i h; simp
      · split_ifs with h; exact hy j h; simp
    have hg := groth B I0 J0 _ hD m (fun i k => U i k / μ) (fun j k => V j k / ν)
      (fun i hi => by
        simp only [div_pow, ← Finset.sum_div]; rw [div_le_one (by positivity)]; exact hUi' i hi)
      (fun j hj => by
        simp only [div_pow, ← Finset.sum_div]; rw [div_le_one (by positivity)]; exact hVj' j hj)
    have e : ∑ i ∈ I0, ∑ j ∈ J0, B i j ^ 2 =
        μ * ν * ∑ i ∈ I0, ∑ j ∈ J0, B i j * (∑ k, U i k / μ * (V j k / ν)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj => ?_
      have : ∑ k, U i k / μ * (V j k / ν) = B i j / (μ * ν) := by
        rw [hUV i (hI0 hi) j (hJ0 hj), Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ => ?_
        field_simp
      rw [this]; field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left hg (by positivity)
  calc var A I0 J0 ≤ bsum (fun i j => (A i j - p) ^ 2) I0 J0 / ((I0.card : ℝ) * J0.card) :=
        var_le_msq A I0 J0 p
    _ ≤ μ * ν * (128 * (8 * δ * ((I.card : ℝ) * J.card))) / ((I.card : ℝ) * J.card / 4) := by
        rw [e0]; apply div_le_div_of_nonneg_right _ (by positivity); exact hsq
    _ = 4096 * (2 * Real.sqrt (R0 + 1) * Real.sqrt v) * δ := by
        have : (I.card : ℝ) ≠ 0 := (card_pos_of I a ha hI).ne'
        have : (J.card : ℝ) ≠ 0 := (card_pos_of J b hb hJ).ne'
        rw [← hμν]; field_simp; ring

end lemma1

end Erdos1088
