import Mathlib

/-!
# Elementary estimates for sums

* `sum_rpow_le`: `∑_{k ≤ K} k^{-s} ≤ K^{1-s}/(1-s)` for `0 < s < 1`.
* `tail_rpow_le`: `∑_{n < k ≤ N} k^{-s} ≤ n^{1-s}/(s-1)` for `1 < s ≤ 2`.
* `sum_rpow_le_Z`: `∑_{1 ≤ k ≤ N} k^{-s} ≤ Z s = 1 + 1/(s-1)`.
* `card_triple_le`: Rankin's trick for `#{(x,y,z) : xyz ≤ V}`.
* `card_le_of_ratios`: fractions with denominators `≤ Q` in an interval of length `ℓ`.
* `geom_sum_le`: dyadic sums.
-/

namespace Erdos938

open Finset Real

/-- Bernoulli step for `0 < p ≤ 1`: `(t-1)^p ≤ t^p - p t^{p-1}` for `t ≥ 1`. -/
lemma bern_step {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ht : 1 ≤ t) :
    (t - 1) ^ p ≤ t ^ p - p * t ^ (p - 1) := by
  have ht0 : 0 < t := by linarith
  have hs : -1 ≤ -1 / t := by
    rw [neg_div, neg_le_neg_iff, div_le_one ht0]; exact ht
  have hnn : 0 ≤ 1 + -1 / t := by linarith
  have hb := rpow_one_add_le_one_add_mul_self hs hp0 hp1
  have h1 : t - 1 = t * (1 + -1 / t) := by field_simp; ring
  rw [h1, mul_rpow ht0.le hnn, rpow_sub_one ht0.ne']
  calc t ^ p * (1 + -1 / t) ^ p ≤ t ^ p * (1 + p * (-1 / t)) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = t ^ p - p * (t ^ p / t) := by field_simp; ring

/-- `∑_{k=1}^K k^{-s} ≤ K^{1-s}/(1-s)` for `0 < s < 1`. -/
theorem sum_rpow_le {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (K : ℕ) :
    ∑ k ∈ Icc 1 K, (k : ℝ) ^ (-s) ≤ (K : ℝ) ^ (1 - s) / (1 - s) := by
  induction K with
  | zero => simp [zero_rpow (by linarith : (1 - s) ≠ 0)]
  | succ K ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hstep : ((K + 1 : ℕ) : ℝ) ^ (-s) ≤
        (((K + 1 : ℕ) : ℝ) ^ (1 - s) - (K : ℝ) ^ (1 - s)) / (1 - s) := by
      have ht : (1 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by push_cast; linarith [K.cast_nonneg (α := ℝ)]
      have hb := bern_step (p := 1 - s) (by linarith) (by linarith) ht
      have e : ((K + 1 : ℕ) : ℝ) - 1 = K := by push_cast; ring
      rw [e] at hb
      rw [le_div_iff₀ (by linarith)]
      have : (1 - s - 1) = -s := by ring
      rw [this] at hb
      linarith
    rw [sub_div] at hstep
    linarith

/-- Step for the tail: `(q) t^{-q-1} ≤ (t-1)^{-q} - t^{-q}` for `t ≥ 2`, `0 < q ≤ 1`. -/
lemma tail_step {q t : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (ht : 2 ≤ t) :
    q * t ^ (-q - 1) ≤ (t - 1) ^ (-q) - t ^ (-q) := by
  have ht0 : 0 < t := by linarith
  have ht1 : 0 < t - 1 := by linarith
  have hb := bern_step hq0.le hq1 (by linarith : (1:ℝ) ≤ t)
  set A := t ^ q
  set B := q * t ^ (q - 1)
  have hA : 0 < A := by positivity
  have hB : 0 ≤ B := by positivity
  have hAB : 0 < (t - 1) ^ q := by positivity
  have hBA : B ≤ A := by linarith [hb, hAB]
  rw [rpow_neg ht1.le, rpow_neg ht0.le]
  have e1 : t ^ (-q - 1) = B / (q * A ^ 2) := by
    simp only [A, B]
    rw [show -q - 1 = (q - 1) - 2 * q by ring, rpow_sub ht0, show (2:ℝ) * q = q * 2 by ring,
      rpow_mul ht0.le]
    field_simp
    norm_cast
  rw [e1]
  have : q * (B / (q * A ^ 2)) = B / A ^ 2 := by field_simp
  rw [this]
  calc B / A ^ 2 ≤ B / (A * (t - 1) ^ q) := by
        apply div_le_div_of_nonneg_left hB (by positivity)
        rw [sq]; exact mul_le_mul_of_nonneg_left (by linarith) hA.le
    _ ≤ (A - (t - 1) ^ q) / (A * (t - 1) ^ q) := by
        apply div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = ((t - 1) ^ q)⁻¹ - A⁻¹ := by field_simp

/-- `∑_{n < k ≤ N} k^{-s} ≤ n^{1-s}/(s-1)` for `1 < s ≤ 2`, `n ≥ 1`. -/
theorem tail_rpow_le {s : ℝ} (hs1 : 1 < s) (hs2 : s ≤ 2) {n : ℕ} (hn : 1 ≤ n) (N : ℕ) :
    ∑ k ∈ Ioc n N, (k : ℝ) ^ (-s) ≤ (n : ℝ) ^ (1 - s) / (s - 1) := by
  have key : ∀ N, n ≤ N → ∑ k ∈ Ioc n N, (k : ℝ) ^ (-s) ≤
      ((n : ℝ) ^ (1 - s) - (N : ℝ) ^ (1 - s)) / (s - 1) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => simp
    | succ N hnN ih =>
      rw [Finset.sum_Ioc_succ_top (by omega)]
      have ht : (2 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
        have : 2 ≤ N + 1 := by omega
        exact_mod_cast this
      have hs := tail_step (q := s - 1) (by linarith) (by linarith) ht
      have e : ((N + 1 : ℕ) : ℝ) - 1 = N := by push_cast; ring
      rw [e, show -(s - 1) - 1 = -s by ring, show -(s - 1) = 1 - s by ring] at hs
      have : ((N + 1 : ℕ) : ℝ) ^ (-s) ≤
          ((N : ℝ) ^ (1 - s) - ((N + 1 : ℕ) : ℝ) ^ (1 - s)) / (s - 1) := by
        rw [le_div_iff₀ (by linarith)]; linarith
      rw [sub_div] at this ih ⊢
      linarith
  rcases Nat.lt_or_ge N n with hNn | hNn
  · rw [Finset.Ioc_eq_empty_of_le hNn.le]; simp
    have : 0 < s - 1 := by linarith
    positivity
  · calc _ ≤ _ := key N hNn
      _ ≤ (n : ℝ) ^ (1 - s) / (s - 1) := by
          apply div_le_div_of_nonneg_right _ (by linarith)
          have : 0 ≤ (N : ℝ) ^ (1 - s) := by positivity
          linarith

/-- The constant `Z s = 1 + 1/(s-1)` bounding `∑ k^{-s}`. -/
noncomputable def Z (s : ℝ) : ℝ := 1 + 1 / (s - 1)

theorem sum_rpow_le_Z {s : ℝ} (hs1 : 1 < s) (hs2 : s ≤ 2) (N : ℕ) :
    ∑ k ∈ Icc 1 N, (k : ℝ) ^ (-s) ≤ Z s := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [Z]; have : 0 < s - 1 := by linarith
    positivity
  have hsplit : Icc 1 N = insert 1 (Ioc 1 N) := by
    ext k; simp; omega
  rw [hsplit, sum_insert (by simp)]
  have := tail_rpow_le hs1 hs2 (le_refl 1) N
  simp only [Nat.cast_one, one_rpow] at this ⊢
  unfold Z; linarith

lemma Z_pos {s : ℝ} (hs1 : 1 < s) : 0 < Z s := by
  unfold Z; have : 0 < s - 1 := by linarith
  positivity

/-- Rankin's trick: `#{(x,y,z) ∈ [1,N]³ : xyz ≤ V} ≤ V^s Z(s)³`. -/
theorem card_triple_le {s : ℝ} (hs1 : 1 < s) (hs2 : s ≤ 2) (N : ℕ) {V : ℝ} (hV : 0 ≤ V) :
    (((Icc 1 N ×ˢ Icc 1 N ×ˢ Icc 1 N).filter
      (fun p : ℕ × ℕ × ℕ => ((p.1 * p.2.1 * p.2.2 : ℕ) : ℝ) ≤ V)).card : ℝ) ≤ V ^ s * Z s ^ 3 := by
  set T := (Icc 1 N ×ˢ Icc 1 N ×ˢ Icc 1 N).filter
      (fun p : ℕ × ℕ × ℕ => ((p.1 * p.2.1 * p.2.2 : ℕ) : ℝ) ≤ V)
  have f : ∀ p : ℕ × ℕ × ℕ, (p.1 : ℝ) ^ (-s) * ((p.2.1 : ℝ) ^ (-s) * (p.2.2 : ℝ) ^ (-s)) =
      ((p.1 * p.2.1 * p.2.2 : ℕ) : ℝ) ^ (-s) := by
    intro p; push_cast
    rw [mul_rpow (by positivity) (by positivity), mul_rpow (by positivity) (by positivity)]; ring
  calc (T.card : ℝ) = ∑ p ∈ T, (1 : ℝ) := by simp
    _ ≤ ∑ p ∈ T, V ^ s * ((p.1 * p.2.1 * p.2.2 : ℕ) : ℝ) ^ (-s) := by
        apply sum_le_sum; intro p hp
        simp only [T, mem_filter, mem_product, mem_Icc] at hp
        have hpos : (0 : ℝ) < ((p.1 * p.2.1 * p.2.2 : ℕ) : ℝ) := by
          have : 0 < p.1 * p.2.1 * p.2.2 := by
            apply Nat.mul_pos (Nat.mul_pos _ _) _ <;> omega
          exact_mod_cast this
        rw [rpow_neg hpos.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]
        exact rpow_le_rpow hpos.le hp.2 (by linarith)
    _ ≤ ∑ p ∈ Icc 1 N ×ˢ Icc 1 N ×ˢ Icc 1 N, V ^ s * ((p.1 * p.2.1 * p.2.2 : ℕ) : ℝ) ^ (-s) := by
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        intros; positivity
    _ = V ^ s * (∑ k ∈ Icc 1 N, (k : ℝ) ^ (-s)) ^ 3 := by
        rw [← mul_sum]; congr 1
        simp_rw [← f]
        rw [sum_product, pow_succ, pow_two]
        simp_rw [sum_product, ← mul_sum, ← sum_mul]
        ring
    _ ≤ V ^ s * Z s ^ 3 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) (sum_rpow_le_Z hs1 hs2 N) 3

/-- Fractions with denominators `≤ Q` in an interval of length `ℓ`: at most `ℓQ² + 1`. -/
theorem card_le_of_ratios {α : Type*} (S : Finset α) (num den : α → ℕ) {Q lo ℓ : ℝ}
    (hℓ : 0 ≤ ℓ) (hden : ∀ a ∈ S, 0 < den a ∧ (den a : ℝ) ≤ Q)
    (hint : ∀ a ∈ S, lo ≤ (num a : ℝ) / den a ∧ (num a : ℝ) / den a ≤ lo + ℓ)
    (hinj : ∀ a ∈ S, ∀ b ∈ S, (num a : ℝ) / den a = (num b : ℝ) / den b → a = b) :
    (S.card : ℝ) ≤ ℓ * Q ^ 2 + 1 := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨a0, ha0⟩
  · simp; positivity
  have hQ : 1 ≤ Q := by
    obtain ⟨h1, h2⟩ := hden a0 ha0
    have : (1 : ℝ) ≤ den a0 := by exact_mod_cast h1
    linarith
  set f : α → ℕ := fun a => ⌊((num a : ℝ) / den a - lo) * Q ^ 2⌋₊
  have hmap : Set.MapsTo f S (range (⌊ℓ * Q ^ 2⌋₊ + 1)) := by
    intro a ha
    simp only [coe_range, Set.mem_Iio, f]
    apply Nat.lt_succ_of_le
    apply Nat.floor_le_floor
    have := hint a ha
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith
  have hinj' : Set.InjOn f S := by
    intro a ha b hb hab
    apply hinj a ha b hb
    by_contra hne
    simp only [f] at hab
    have hda := hden a ha
    have hdb := hden b hb
    have hpa : (0 : ℝ) < den a := by exact_mod_cast hda.1
    have hpb : (0 : ℝ) < den b := by exact_mod_cast hdb.1
    -- the two fractions differ by at least 1/Q²
    have hsep : 1 / Q ^ 2 ≤ |(num a : ℝ) / den a - (num b : ℝ) / den b| := by
      have e : (num a : ℝ) / den a - (num b : ℝ) / den b =
          ((num a * den b : ℤ) - (num b * den a : ℤ) : ℤ) / ((den a : ℝ) * den b) := by
        push_cast; field_simp
      have hz : ((num a * den b : ℤ) - (num b * den a : ℤ) : ℤ) ≠ 0 := by
        intro hz
        apply hne
        rw [div_eq_div_iff hpa.ne' hpb.ne']
        have : ((num a * den b : ℤ) : ℝ) = ((num b * den a : ℤ) : ℝ) := by
          rw [sub_eq_zero] at hz; rw [hz]
        push_cast at this; linarith
      rw [e, abs_div, abs_of_pos (mul_pos hpa hpb)]
      have h1 : (1 : ℝ) ≤ |(((num a * den b : ℤ) - (num b * den a : ℤ) : ℤ) : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hz
      have h2 : (den a : ℝ) * den b ≤ Q ^ 2 := by
        rw [sq]; exact mul_le_mul hda.2 hdb.2 hpb.le (by linarith)
      calc 1 / Q ^ 2 ≤ 1 / ((den a : ℝ) * den b) := by
            apply div_le_div_of_nonneg_left (by norm_num) (mul_pos hpa hpb) h2
        _ ≤ _ := by apply div_le_div_of_nonneg_right h1 (mul_pos hpa hpb).le
    -- equal floors force distance < 1/Q²
    have ia := hint a ha
    have ib := hint b hb
    set u := ((num a : ℝ) / den a - lo) * Q ^ 2
    set v := ((num b : ℝ) / den b - lo) * Q ^ 2
    have hu : 0 ≤ u := mul_nonneg (by linarith) (by positivity)
    have hv : 0 ≤ v := mul_nonneg (by linarith) (by positivity)
    have h1 := Nat.floor_le hu
    have h2 := Nat.lt_floor_add_one u
    have h3 := Nat.floor_le hv
    have h4 := Nat.lt_floor_add_one v
    rw [hab] at h1 h2
    have huv : |u - v| < 1 := by rw [abs_lt]; constructor <;> linarith
    have : u - v = ((num a : ℝ) / den a - (num b : ℝ) / den b) * Q ^ 2 := by
      simp only [u, v]; ring
    rw [this, abs_mul, abs_of_pos (by positivity : (0:ℝ) < Q ^ 2)] at huv
    have := mul_le_mul_of_nonneg_right hsep (by positivity : (0:ℝ) ≤ Q ^ 2)
    rw [div_mul_cancel₀ _ (by positivity)] at this
    linarith
  have := card_le_card_of_injOn f hmap hinj'
  rw [card_range] at this
  calc (S.card : ℝ) ≤ ((⌊ℓ * Q ^ 2⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast this
    _ ≤ ℓ * Q ^ 2 + 1 := by push_cast; linarith [Nat.floor_le (by positivity : 0 ≤ ℓ * Q ^ 2)]

/-- Integers in `[1, N]` below `t`: at most `t`. -/
lemma card_le_real (N : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (((Icc 1 N).filter (fun a : ℕ => (a : ℝ) ≤ t)).card : ℝ) ≤ t := by
  have hsub : (Icc 1 N).filter (fun a : ℕ => (a : ℝ) ≤ t) ⊆ Icc 1 ⌊t⌋₊ := by
    intro a ha
    simp only [mem_filter, mem_Icc] at ha ⊢
    exact ⟨ha.1.1, Nat.le_floor ha.2⟩
  calc _ ≤ ((Icc 1 ⌊t⌋₊).card : ℝ) := by exact_mod_cast card_le_card hsub
    _ = ⌊t⌋₊ := by simp
    _ ≤ t := Nat.floor_le ht

/-- Geometric sum: `∑_{j ≤ J} (2^j)^θ ≤ (2^J)^θ · 2^θ/(2^θ-1)`. -/
theorem geom_sum_le {θ : ℝ} (hθ : 0 < θ) (J : ℕ) :
    ∑ j ∈ range (J + 1), ((2 : ℝ) ^ j) ^ θ ≤ ((2 : ℝ) ^ J) ^ θ * (2 ^ θ / (2 ^ θ - 1)) := by
  set q : ℝ := 2 ^ θ
  have hq : 1 < q := one_lt_rpow (by norm_num) hθ
  have e : ∀ j : ℕ, ((2 : ℝ) ^ j) ^ θ = q ^ j := by
    intro j; rw [← rpow_natCast, ← rpow_mul (by norm_num), mul_comm, rpow_mul (by norm_num)]
    simp [q]
  simp_rw [e]
  rw [geom_sum_eq hq.ne']
  rw [div_le_iff₀ (by linarith)]
  have : q ^ J * (q / (q - 1)) * (q - 1) = q ^ (J + 1) := by
    field_simp; ring
  rw [this]; linarith [pow_pos (by linarith : (0:ℝ) < q) (J + 1)]

end Erdos938
