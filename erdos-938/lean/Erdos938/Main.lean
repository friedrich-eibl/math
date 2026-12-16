import Erdos938.Block

/-!
# Theorem 1: `R(X) ≪ X^{2/5}`, `A(X) ≪ X^{9/20}`, and `A` unbounded iff `R` unbounded
-/

namespace Erdos938

open Finset Real Classical

/-- `#blk M ≪ M^{2/5}` for `M ≥ 36`. -/
theorem card_blk_large {M : ℕ} (hM : 36 ≤ M) :
    ((blk M).card : ℝ) ≤ 70000 * (M : ℝ) ^ (2 / 5 : ℝ) := by
  set Y : ℝ := (M : ℝ) ^ (1 / 5 : ℝ)
  set T : ℝ := (M : ℝ) ^ (1 / 4 : ℝ)
  let tl : ℕ → Finset (ℕ × ℕ) := fun i => (blk M).filter (fun p => Y < rb (tm p i))
  let pr : ℕ → ℕ → Finset (ℕ × ℕ) := fun i j => (blk M).filter (fun p =>
    (rb (tm p i) : ℝ) ≤ Y ∧ (rb (tm p j) : ℝ) ≤ Y ∧ T < ((rb (tm p i) * rb (tm p j) : ℕ) : ℝ))
  let sm := (blk M).filter (fun p => ((rb (tm p 0) * rb (tm p 1) : ℕ) : ℝ) ≤ T ∧
        ((rb (tm p 0) * rb (tm p 2) : ℕ) : ℝ) ≤ T ∧ ((rb (tm p 1) * rb (tm p 2) : ℕ) : ℝ) ≤ T)
  have hsub : blk M ⊆ tl 0 ∪ tl 1 ∪ tl 2 ∪ pr 0 1 ∪ pr 0 2 ∪ pr 1 2 ∪ sm := by
    intro p hp
    simp only [tl, pr, sm, mem_union, mem_filter]
    by_cases h0 : Y < rb (tm p 0)
    · left; left; left; left; left; left; exact ⟨hp, h0⟩
    by_cases h1 : Y < rb (tm p 1)
    · left; left; left; left; left; right; exact ⟨hp, h1⟩
    by_cases h2 : Y < rb (tm p 2)
    · left; left; left; left; right; exact ⟨hp, h2⟩
    push Not at h0 h1 h2
    by_cases q1 : T < ((rb (tm p 0) * rb (tm p 1) : ℕ) : ℝ)
    · left; left; left; right; exact ⟨hp, h0, h1, q1⟩
    by_cases q2 : T < ((rb (tm p 0) * rb (tm p 2) : ℕ) : ℝ)
    · left; left; right; exact ⟨hp, h0, h2, q2⟩
    by_cases q3 : T < ((rb (tm p 1) * rb (tm p 2) : ℕ) : ℝ)
    · left; right; exact ⟨hp, h1, h2, q3⟩
    push Not at q1 q2 q3
    right; exact ⟨hp, q1, q2, q3⟩
  have hc := card_le_card hsub
  have hu : ((tl 0 ∪ tl 1 ∪ tl 2 ∪ pr 0 1 ∪ pr 0 2 ∪ pr 1 2 ∪ sm).card : ℝ) ≤
      (tl 0).card + (tl 1).card + (tl 2).card + (pr 0 1).card + (pr 0 2).card + (pr 1 2).card +
        sm.card := by
    norm_cast
    refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
    refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
    refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
    refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
    refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
    exact card_union_le _ _
  have t0 := card_tail (M := M) (by omega) (i := 0) (by norm_num)
  have t1 := card_tail (M := M) (by omega) (i := 1) (by norm_num)
  have t2 := card_tail (M := M) (by omega) (i := 2) (by norm_num)
  have p01 := card_pair hM (i := 0) (j := 1) (by norm_num) (by norm_num) (by norm_num)
  have p02 := card_pair hM (i := 0) (j := 2) (by norm_num) (by norm_num) (by norm_num)
  have p12 := card_pair hM (i := 1) (j := 2) (by norm_num) (by norm_num) (by norm_num)
  have s0 := card_small hM
  have hpos : 0 ≤ (M : ℝ) ^ (2 / 5 : ℝ) := by positivity
  calc ((blk M).card : ℝ) ≤ _ := by exact_mod_cast hc
    _ ≤ _ := hu
    _ ≤ 70000 * (M : ℝ) ^ (2 / 5 : ℝ) := by
        simp only [tl, pr, sm] at *
        linarith

/-- `#blk M ≤ 70000 M^{2/5}` for all `M ≥ 1`. -/
theorem card_blk {M : ℕ} (hM : 1 ≤ M) : ((blk M).card : ℝ) ≤ 70000 * (M : ℝ) ^ (2 / 5 : ℝ) := by
  rcases le_or_gt 36 M with h | h
  · exact card_blk_large h
  · have hsub : blk M ⊆ range (2 * M) ×ˢ range (2 * M) := filter_subset _ _
    have h1 := card_le_card hsub
    rw [card_product, card_range] at h1
    have h2 : (2 * M) * (2 * M) ≤ 72 * 72 := Nat.mul_le_mul (by omega) (by omega)
    have h3 : (1 : ℝ) ≤ (M : ℝ) ^ (2 / 5 : ℝ) := one_le_rpow (by exact_mod_cast hM) (by norm_num)
    have : ((blk M).card : ℝ) ≤ 72 * 72 := by exact_mod_cast h1.trans h2
    linarith

/-- The finset counted by `R`. -/
lemma R_eq (X : ℕ) : R X = ((range (X + 1) ×ˢ range (X + 1)).filter
    (fun p => ConsecAP p.1 p.2 ∧ Reduced p.1 p.2 ∧ p.1 + 2 * p.2 ≤ X)).card := rfl

lemma A_eq (X : ℕ) : A X = ((range (X + 1) ×ˢ range (X + 1)).filter
    (fun p => ConsecAP p.1 p.2 ∧ p.1 + 2 * p.2 ≤ X)).card := rfl

/-- **Theorem 1 (a).** -/
theorem R_bound : RBoundStatement := by
  set K0 : ℝ := (2 : ℝ) ^ (2 / 5 : ℝ) / ((2 : ℝ) ^ (2 / 5 : ℝ) - 1)
  have hK0 : 0 < K0 := by
    have : 1 < (2 : ℝ) ^ (2 / 5 : ℝ) := one_lt_rpow (by norm_num) (by norm_num)
    simp only [K0]; apply div_pos (by linarith) (by linarith)
  refine ⟨70000 * K0, fun X => ?_⟩
  rcases Nat.eq_zero_or_pos X with rfl | hX
  · rw [R_eq]
    have : ((range (0 + 1) ×ˢ range (0 + 1)).filter
        (fun p : ℕ × ℕ => ConsecAP p.1 p.2 ∧ Reduced p.1 p.2 ∧ p.1 + 2 * p.2 ≤ 0)) = ∅ := by
      rw [filter_eq_empty_iff]; intro p _ hp; have := hp.1.d_pos; omega
    rw [this]; simp
  set J := Nat.log 2 X
  have hsub : (range (X + 1) ×ˢ range (X + 1)).filter
      (fun p => ConsecAP p.1 p.2 ∧ Reduced p.1 p.2 ∧ p.1 + 2 * p.2 ≤ X) ⊆
      (range (J + 1)).biUnion (fun j => blk (2 ^ j)) := by
    intro p hp
    simp only [mem_filter] at hp
    obtain ⟨-, hc, hr, hle⟩ := hp
    have hm1 : 1 ≤ p.1 + p.2 := by have := hc.d_pos; omega
    have hlo := Nat.pow_log_le_self 2 (show p.1 + p.2 ≠ 0 by omega)
    have hhi := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (p.1 + p.2)
    have hJ : Nat.log 2 (p.1 + p.2) ≤ J := Nat.log_mono_right (by omega)
    rw [pow_succ] at hhi
    rw [mem_biUnion]
    refine ⟨Nat.log 2 (p.1 + p.2), ?_, ?_⟩
    · rw [mem_range]; omega
    · rw [mem_blk]
      exact ⟨hc, hr, hlo, by omega⟩
  have h1 := (card_le_card hsub).trans card_biUnion_le
  rw [R_eq]
  have h2 : (∑ j ∈ range (J + 1), (blk (2 ^ j)).card : ℝ) ≤
      ∑ j ∈ range (J + 1), 70000 * ((2 : ℝ) ^ j) ^ (2 / 5 : ℝ) := by
    apply sum_le_sum; intro j _
    have := card_blk (M := 2 ^ j) (Nat.one_le_two_pow)
    push_cast at this; exact this
  have h3 := geom_sum_le (θ := 2 / 5) (by norm_num) J
  have h4 : ((2 : ℝ) ^ J) ^ (2 / 5 : ℝ) ≤ (X : ℝ) ^ (2 / 5 : ℝ) := by
    apply rpow_le_rpow (by positivity) _ (by norm_num)
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  calc _ ≤ (∑ j ∈ range (J + 1), (blk (2 ^ j)).card : ℝ) := by exact_mod_cast h1
    _ ≤ _ := h2
    _ = 70000 * ∑ j ∈ range (J + 1), ((2 : ℝ) ^ j) ^ (2 / 5 : ℝ) := by rw [mul_sum]
    _ ≤ 70000 * (((2 : ℝ) ^ J) ^ (2 / 5 : ℝ) * K0) := by
        apply mul_le_mul_of_nonneg_left h3 (by norm_num)
    _ ≤ 70000 * ((X : ℝ) ^ (2 / 5 : ℝ) * K0) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul_of_nonneg_right h4 hK0.le
    _ = 70000 * K0 * (X : ℝ) ^ (2 / 5 : ℝ) := by ring

/-! ### From `R` to `A` -/

/-- Content bound: `k² ≤ d ≤ 2⌊√X⌋ + 1`. -/
lemma content_le {x d X : ℕ} (h : ConsecAP x d) (hX : x + 2 * d ≤ X) :
    content x d ≤ Nat.sqrt (2 * Nat.sqrt X + 1) := by
  obtain ⟨s, h1, h2, h3⟩ := h.step_bound
  have hs : s ≤ Nat.sqrt X := Nat.le_sqrt.2 (by omega)
  have hk2 : content x d ^ 2 ≤ d := Nat.le_of_dvd h.d_pos (content_sq_dvd h).2
  apply Nat.le_sqrt.2
  rw [← sq]; omega

/-- `A(X) ≤ ∑_{k ≤ K} R(X/k²)`. -/
theorem A_le_sum (X : ℕ) :
    A X ≤ ∑ k ∈ Icc 1 (Nat.sqrt (2 * Nat.sqrt X + 1)), R (X / k ^ 2) := by
  set K := Nat.sqrt (2 * Nat.sqrt X + 1)
  rw [A_eq]
  set S := (range (X + 1) ×ˢ range (X + 1)).filter (fun p => ConsecAP p.1 p.2 ∧ p.1 + 2 * p.2 ≤ X)
  let Rs : ℕ → Finset (ℕ × ℕ) := fun Y => (range (Y + 1) ×ˢ range (Y + 1)).filter
    (fun p => ConsecAP p.1 p.2 ∧ Reduced p.1 p.2 ∧ p.1 + 2 * p.2 ≤ Y)
  have : ∑ k ∈ Icc 1 K, R (X / k ^ 2) = ((Icc 1 K).sigma (fun k => Rs (X / k ^ 2))).card := by
    rw [card_sigma]; rfl
  rw [this]
  apply card_le_card_of_injOn
    (fun p => (⟨content p.1 p.2, (p.1 / content p.1 p.2 ^ 2, p.2 / content p.1 p.2 ^ 2)⟩ :
      Σ _ : ℕ, ℕ × ℕ))
  · intro p hp
    simp only [S, coe_filter, mem_product, mem_range, Set.mem_ofPred_eq] at hp
    obtain ⟨-, hc, hle⟩ := hp
    simp only [coe_sigma, Set.mem_sigma_iff, coe_Icc, Set.mem_Icc, Rs, coe_filter, mem_product,
      mem_range, Set.mem_ofPred_eq]
    have hk := content_pos p.1 p.2
    obtain ⟨hr1, hr2⟩ := reduce hc
    obtain ⟨e1, e2⟩ := reduce_eq hc
    set k := content p.1 p.2
    have hk2 : 0 < k ^ 2 := by positivity
    have hle' : p.1 / k ^ 2 + 2 * (p.2 / k ^ 2) ≤ X / k ^ 2 := by
      apply (Nat.le_div_iff_mul_le hk2).2
      have : (p.1 / k ^ 2 + 2 * (p.2 / k ^ 2)) * k ^ 2 = p.1 + 2 * p.2 := by
        rw [add_mul, mul_assoc, Nat.div_mul_cancel (content_sq_dvd hc).1,
          Nat.div_mul_cancel (content_sq_dvd hc).2]
      omega
    have z1 := Nat.zero_le (p.1 / k ^ 2)
    have z2 := Nat.zero_le (p.2 / k ^ 2)
    exact ⟨⟨hk, content_le hc hle⟩, ⟨by omega, by omega⟩, hr1, hr2, hle'⟩
  · intro p hp q hq hpq
    simp only [S, coe_filter, Set.mem_ofPred_eq] at hp hq
    simp only [Sigma.mk.injEq] at hpq
    obtain ⟨hk, hrest⟩ := hpq
    have hrest' := eq_of_heq hrest
    simp only [Prod.mk.injEq] at hrest'
    obtain ⟨e1, e2⟩ := reduce_eq hp.2.1
    obtain ⟨f1, f2⟩ := reduce_eq hq.2.1
    refine Prod.ext ?_ ?_
    · calc p.1 = content p.1 p.2 ^ 2 * (p.1 / content p.1 p.2 ^ 2) := e1
        _ = content q.1 q.2 ^ 2 * (q.1 / content q.1 q.2 ^ 2) := by rw [hrest'.1, hk]
        _ = q.1 := f1.symm
    · calc p.2 = content p.1 p.2 ^ 2 * (p.2 / content p.1 p.2 ^ 2) := e2
        _ = content q.1 q.2 ^ 2 * (q.2 / content q.1 q.2 ^ 2) := by rw [hrest'.2, hk]
        _ = q.2 := f2.symm

/-- **Theorem 1 (b).** -/
theorem A_bound : ABoundStatement := by
  obtain ⟨C, hC⟩ := R_bound
  have hC0 : 0 ≤ C := by
    have := hC 1
    have h1 : (0 : ℝ) ≤ R 1 := by positivity
    simp at this; linarith
  refine ⟨5 * 3 ^ (1 / 10 : ℝ) * C, fun X => ?_⟩
  rcases Nat.eq_zero_or_pos X with rfl | hX
  · rw [A_eq]
    have : ((range (0 + 1) ×ˢ range (0 + 1)).filter
        (fun p : ℕ × ℕ => ConsecAP p.1 p.2 ∧ p.1 + 2 * p.2 ≤ 0)) = ∅ := by
      rw [filter_eq_empty_iff]; intro p _ hp; have := hp.1.d_pos; omega
    rw [this]; simp
  set K := Nat.sqrt (2 * Nat.sqrt X + 1)
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have h1 := A_le_sum X
  have h2 : ∀ k ∈ Icc 1 K, (R (X / k ^ 2) : ℝ) ≤ C * (X : ℝ) ^ (2 / 5 : ℝ) * (k : ℝ) ^ (-(4 / 5 : ℝ)) := by
    intro k hk
    simp only [mem_Icc] at hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk.1
    refine (hC _).trans ?_
    have hdiv : ((X / k ^ 2 : ℕ) : ℝ) ≤ (X : ℝ) / (k : ℝ) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self X (k ^ 2)
    have : ((X / k ^ 2 : ℕ) : ℝ) ^ (2 / 5 : ℝ) ≤ (X : ℝ) ^ (2 / 5 : ℝ) * (k : ℝ) ^ (-(4 / 5 : ℝ)) := by
      calc ((X / k ^ 2 : ℕ) : ℝ) ^ (2 / 5 : ℝ) ≤ ((X : ℝ) / (k : ℝ) ^ 2) ^ (2 / 5 : ℝ) :=
            rpow_le_rpow (by positivity) hdiv (by norm_num)
        _ = _ := by
            rw [div_rpow (by positivity) (by positivity), ← rpow_natCast, ← rpow_mul hk0.le,
              rpow_neg hk0.le, div_eq_mul_inv]
            norm_num
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left this hC0
  have h3 := sum_rpow_le (s := 4 / 5) (by norm_num) (by norm_num) K
  have hK : (K : ℝ) ≤ (3 * Real.sqrt X) ^ (1 / 2 : ℝ) := by
    rw [← sqrt_eq_rpow, Real.le_sqrt (by positivity) (by positivity)]
    have hK2 : K * K ≤ 2 * Nat.sqrt X + 1 := Nat.sqrt_le _
    have hs : (Nat.sqrt X : ℝ) ≤ Real.sqrt X := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      exact_mod_cast (Nat.sqrt_le' X)
    have hs1 : (1 : ℝ) ≤ Real.sqrt X := by rw [Real.le_sqrt (by norm_num) (by positivity)]; simpa
    have : ((K * K : ℕ) : ℝ) ≤ ((2 * Nat.sqrt X + 1 : ℕ) : ℝ) := by exact_mod_cast hK2
    push_cast at this; rw [sq]; linarith
  have hK15 : (K : ℝ) ^ (1 - 4 / 5 : ℝ) ≤ 3 ^ (1 / 10 : ℝ) * (X : ℝ) ^ (1 / 20 : ℝ) := by
    calc (K : ℝ) ^ (1 - 4 / 5 : ℝ) ≤ ((3 * Real.sqrt X) ^ (1 / 2 : ℝ)) ^ (1 - 4 / 5 : ℝ) :=
          rpow_le_rpow (by positivity) hK (by norm_num)
      _ = 3 ^ (1 / 10 : ℝ) * (X : ℝ) ^ (1 / 20 : ℝ) := by
          rw [← rpow_mul (by positivity), mul_rpow (by norm_num) (by positivity), sqrt_eq_rpow,
            ← rpow_mul (by positivity)]
          norm_num
  have hXe : (X : ℝ) ^ (2 / 5 : ℝ) * (X : ℝ) ^ (1 / 20 : ℝ) = (X : ℝ) ^ (9 / 20 : ℝ) := by
    rw [← rpow_add (by positivity)]; norm_num
  calc (A X : ℝ) ≤ ∑ k ∈ Icc 1 K, (R (X / k ^ 2) : ℝ) := by exact_mod_cast h1
    _ ≤ ∑ k ∈ Icc 1 K, C * (X : ℝ) ^ (2 / 5 : ℝ) * (k : ℝ) ^ (-(4 / 5 : ℝ)) := sum_le_sum h2
    _ = C * (X : ℝ) ^ (2 / 5 : ℝ) * ∑ k ∈ Icc 1 K, (k : ℝ) ^ (-(4 / 5 : ℝ)) := by rw [mul_sum]
    _ ≤ C * (X : ℝ) ^ (2 / 5 : ℝ) * ((K : ℝ) ^ (1 - 4 / 5 : ℝ) / (1 - 4 / 5)) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ ≤ C * (X : ℝ) ^ (2 / 5 : ℝ) * (3 ^ (1 / 10 : ℝ) * (X : ℝ) ^ (1 / 20 : ℝ) / (1 - 4 / 5)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact div_le_div_of_nonneg_right hK15 (by norm_num)
    _ = 5 * 3 ^ (1 / 10 : ℝ) * C * ((X : ℝ) ^ (2 / 5 : ℝ) * (X : ℝ) ^ (1 / 20 : ℝ)) := by ring
    _ = _ := by rw [hXe]

/-! ### Unboundedness -/

lemma R_le_A (X : ℕ) : R X ≤ A X := by
  rw [R_eq, A_eq]
  apply card_le_card
  intro p; simp only [mem_filter]; tauto

/-- **Theorem 1 (c).** -/
theorem unbounded_iff : UnboundedIffStatement := by
  constructor
  · intro hA N
    by_contra hcon
    push Not at hcon
    -- R bounded: finitely many reduced progressions
    obtain ⟨X0, hX0⟩ : ∃ X0, ∀ p : ℕ × ℕ, ConsecAP p.1 p.2 → Reduced p.1 p.2 →
        p.1 + 2 * p.2 ≤ X0 := by
      by_contra hne
      push Not at hne
      -- build N+1 distinct reduced progressions
      have : ∀ n : ℕ, ∃ X, n ≤ R X := by
        intro n
        induction n with
        | zero => exact ⟨0, Nat.zero_le _⟩
        | succ n ih =>
          obtain ⟨X, hX⟩ := ih
          obtain ⟨p, hp1, hp2, hp3⟩ := hne X
          refine ⟨p.1 + 2 * p.2, ?_⟩
          rw [R_eq] at hX; rw [R_eq]
          have hsub : ((range (X + 1) ×ˢ range (X + 1)).filter
              (fun p => ConsecAP p.1 p.2 ∧ Reduced p.1 p.2 ∧ p.1 + 2 * p.2 ≤ X)) ⊂
              ((range (p.1 + 2 * p.2 + 1) ×ˢ range (p.1 + 2 * p.2 + 1)).filter
              (fun q => ConsecAP q.1 q.2 ∧ Reduced q.1 q.2 ∧ q.1 + 2 * q.2 ≤ p.1 + 2 * p.2)) := by
            rw [ssubset_iff_of_subset]
            · refine ⟨p, ?_, ?_⟩
              · simp only [mem_filter, mem_product, mem_range]
                refine ⟨⟨by omega, by omega⟩, hp1, hp2, le_rfl⟩
              · simp only [mem_filter]; omega
            · intro q hq
              simp only [mem_filter, mem_product, mem_range] at hq ⊢
              refine ⟨⟨by omega, by omega⟩, hq.2.1, hq.2.2.1, by omega⟩
          have := card_lt_card hsub
          omega
      obtain ⟨X, hX⟩ := this N
      exact absurd hX (by have := hcon X; omega)
    -- every progression is k² times a reduced one with k bounded
    obtain ⟨B, hB⟩ := hA ((range ((3 * X0 + 2) ^ 2 * (X0 + 1)) ×ˢ range ((3 * X0 + 2) ^ 2 * (X0 + 1))).card + 1)
    have hsub : (range (B + 1) ×ˢ range (B + 1)).filter
        (fun p => ConsecAP p.1 p.2 ∧ p.1 + 2 * p.2 ≤ B) ⊆
        range ((3 * X0 + 2) ^ 2 * (X0 + 1)) ×ˢ range ((3 * X0 + 2) ^ 2 * (X0 + 1)) := by
      intro p hp
      simp only [mem_filter] at hp
      obtain ⟨-, hc, -⟩ := hp
      obtain ⟨hr1, hr2⟩ := reduce hc
      obtain ⟨e1, e2⟩ := reduce_eq hc
      set k := content p.1 p.2
      set x' := p.1 / k ^ 2
      set d' := p.2 / k ^ 2
      have hb := hX0 (x', d') hr1 hr2
      simp only at hb
      have hd' := hr1.d_pos
      obtain ⟨s, hs1, hs2, hs3⟩ := hc.step_bound
      have hk := content_pos p.1 p.2
      have hm' : x' + d' ≤ X0 := by omega
      have hmk : p.1 + p.2 = k ^ 2 * (x' + d') := by rw [mul_add, ← e1, ← e2]
      have h1 : s * s < k * (X0 + 1) * (k * (X0 + 1)) := by
        have : k ^ 2 * (x' + d') ≤ k ^ 2 * X0 := Nat.mul_le_mul_left _ hm'
        have : k ^ 2 * X0 < k * (X0 + 1) * (k * (X0 + 1)) := by
          have : k * (X0 + 1) * (k * (X0 + 1)) = k ^ 2 * (X0 + 1) * (X0 + 1) := by ring
          rw [this]
          have hk2 : 0 < k ^ 2 := by positivity
          nlinarith
        omega
      have h2 : s < k * (X0 + 1) := Nat.mul_self_lt_mul_self_iff.1 h1
      have h3 : k ^ 2 * 1 ≤ k ^ 2 * d' := Nat.mul_le_mul_left _ hd'
      have h4 : k ^ 2 * d' ≤ 2 * s + 1 := by rw [e2] at hs3; exact hs3
      have h5 : k * k < k * (2 * (X0 + 1)) := by
        have : k * (2 * (X0 + 1)) = 2 * (k * (X0 + 1)) := by ring
        rw [this]
        have e : k * k = k ^ 2 * 1 := by ring
        rw [e]
        calc k ^ 2 * 1 ≤ k ^ 2 * d' := h3
          _ ≤ 2 * s + 1 := h4
          _ < 2 * (k * (X0 + 1)) := by omega
      have hkb : k < 2 * (X0 + 1) := Nat.lt_of_mul_lt_mul_left h5
      have hk3 : k ^ 2 ≤ (3 * X0 + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have hx'b : x' < X0 + 1 := by omega
      have hd'b : d' < X0 + 1 :=
        lt_of_le_of_lt (le_trans (Nat.le_add_left _ _) hm') (Nat.lt_succ_self _)
      have hpos : 0 < (3 * X0 + 2) ^ 2 := by positivity
      simp only [mem_product, mem_range]
      constructor
      · rw [e1]; exact Nat.mul_lt_mul_of_le_of_lt hk3 hx'b hpos
      · rw [e2]; exact Nat.mul_lt_mul_of_le_of_lt hk3 hd'b hpos
    have := card_le_card hsub
    rw [A_eq] at hB
    omega
  · intro hR N
    obtain ⟨X, hX⟩ := hR N
    exact ⟨X, hX.trans (R_le_A X)⟩

end Erdos938
