import Erdos938.Basic

/-!
# Consecutive progressions: step bound, rigidity, reduction

* `step_bound`: `d ≤ 2s + 1` where `s² < m = x + d ≤ (s+1)²` (the greatest square below `m`
  is powerful, so it is at most `x`).
* `eq_of_term`: a consecutive progression is determined by one term and its position.
* `reduce`: dividing by `k²`, `k = gcd(a₀,a₁,a₂)`, gives a reduced consecutive progression.
-/

namespace Erdos938

open Finset Classical

lemma ConsecAP.d_pos {x d : ℕ} (h : ConsecAP x d) : 0 < d := h.1
lemma ConsecAP.p0 {x d : ℕ} (h : ConsecAP x d) : Powerful x := h.2.1
lemma ConsecAP.p1 {x d : ℕ} (h : ConsecAP x d) : Powerful (x + d) := h.2.2.1
lemma ConsecAP.p2 {x d : ℕ} (h : ConsecAP x d) : Powerful (x + 2 * d) := h.2.2.2.1
lemma ConsecAP.gap {x d : ℕ} (h : ConsecAP x d) {n : ℕ} (h1 : x < n) (h2 : n < x + 2 * d)
    (h3 : n ≠ x + d) : ¬ Powerful n := h.2.2.2.2 n h1 h2 h3
lemma ConsecAP.x_pos {x d : ℕ} (h : ConsecAP x d) : 0 < x := h.p0.pos

/-- The step bound: with `s = ⌊√(m-1)⌋`, `d ≤ 2s+1`. -/
theorem ConsecAP.step_bound {x d : ℕ} (h : ConsecAP x d) :
    ∃ s, s * s + 1 ≤ x + d ∧ x + d ≤ (s + 1) * (s + 1) ∧ d ≤ 2 * s + 1 := by
  have hx := h.x_pos
  have hd := h.d_pos
  set s := Nat.sqrt (x + d - 1)
  have h1 : s * s ≤ x + d - 1 := Nat.sqrt_le (x + d - 1)
  have h2 : x + d - 1 < (s + 1) * (s + 1) := Nat.lt_succ_sqrt (x + d - 1)
  have hs : 0 < s := Nat.sqrt_pos.2 (by omega)
  refine ⟨s, by omega, by omega, ?_⟩
  -- the square s² is powerful and below m, so it is ≤ x
  have hsq : s * s ≤ x := by
    by_contra hc
    push_neg at hc
    exact h.gap hc (by omega) (by omega) (by simpa [sq] using powerful_sq hs)
  have e : (s + 1) * (s + 1) = s * s + 2 * s + 1 := by ring
  omega

/-- Real form of the step bound: `d ≤ 3√m`. -/
theorem ConsecAP.step_real {x d : ℕ} (h : ConsecAP x d) :
    (d : ℝ) ≤ 3 * Real.sqrt (x + d) := by
  obtain ⟨s, h1, h2, h3⟩ := h.step_bound
  have hs : (s : ℝ) ≤ Real.sqrt (x + d) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    exact_mod_cast (show s * s ≤ x + d by omega) |>.trans_eq' (by ring)
  have h1' : (1 : ℝ) ≤ Real.sqrt (x + d) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    have : 1 ≤ x + d := by omega
    exact_mod_cast (by simpa using this)
  have : (d : ℝ) ≤ 2 * s + 1 := by exact_mod_cast h3
  linarith

/-- For `m ≥ 36`, `2d ≤ m`. -/
theorem ConsecAP.two_d_le {x d : ℕ} (h : ConsecAP x d) (hm : 36 ≤ x + d) : 2 * d ≤ x + d := by
  obtain ⟨s, h1, h2, h3⟩ := h.step_bound
  have : 5 ≤ s := by nlinarith
  nlinarith

/-- A consecutive progression is determined by its first term. -/
lemma eq_of_first {x d x' d' : ℕ} (h : ConsecAP x d) (h' : ConsecAP x' d') (hx : x = x') :
    d = d' := by
  subst hx
  have := h.d_pos; have := h'.d_pos
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hl | hl
  · exact h'.gap (n := x + d) (by have := h.d_pos; omega) (by omega) (by omega) h.p1
  · exact h.gap (n := x + d') (by have := h'.d_pos; omega) (by omega) (by omega) h'.p1

lemma eq_of_mid {x d x' d' : ℕ} (h : ConsecAP x d) (h' : ConsecAP x' d') (hm : x + d = x' + d') :
    d = d' := by
  have := h.d_pos; have := h'.d_pos
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hl | hl
  · exact h'.gap (n := x) (by omega) (by omega) (by omega) h.p0
  · exact h.gap (n := x') (by omega) (by omega) (by omega) h'.p0

lemma eq_of_last {x d x' d' : ℕ} (h : ConsecAP x d) (h' : ConsecAP x' d')
    (hm : x + 2 * d = x' + 2 * d') : d = d' := by
  have := h.d_pos; have := h'.d_pos
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hl | hl
  · exact h'.gap (n := x + d) (by omega) (by omega) (by omega) h.p1
  · exact h.gap (n := x' + d') (by omega) (by omega) (by omega) h'.p1

/-- A consecutive progression is determined by its `i`-th term (`i < 3`). -/
theorem eq_of_term {x d x' d' i : ℕ} (hi : i < 3) (h : ConsecAP x d) (h' : ConsecAP x' d')
    (he : x + i * d = x' + i * d') : x = x' ∧ d = d' := by
  interval_cases i
  · simp at he; exact ⟨he, eq_of_first h h' he⟩
  · simp at he; have := eq_of_mid h h' he; omega
  · have := eq_of_last h h' he; omega

/-! ### Content and reduction -/

/-- The content `gcd(a₀, a₁, a₂)`. -/
noncomputable def content (x d : ℕ) : ℕ :=
  Nat.gcd (Nat.gcd (ra x) (ra (x + d))) (ra (x + 2 * d))

lemma content_pos (x d : ℕ) : 0 < content x d :=
  Nat.gcd_pos_of_pos_right _ (ra_pos _)

lemma content_dvd0 (x d : ℕ) : content x d ∣ ra x :=
  (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
lemma content_dvd1 (x d : ℕ) : content x d ∣ ra (x + d) :=
  (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
lemma content_dvd2 (x d : ℕ) : content x d ∣ ra (x + 2 * d) := Nat.gcd_dvd_right _ _

theorem reduced_iff {x d : ℕ} (h : ConsecAP x d) : Reduced x d ↔ content x d = 1 := by
  constructor
  · intro hr
    have hk := content_pos x d
    have e0 := (sq_dvd_powerful_iff h.p0 hk).2 (content_dvd0 x d)
    have e1 := (sq_dvd_powerful_iff h.p1 hk).2 (content_dvd1 x d)
    have e2 := (sq_dvd_powerful_iff h.p2 hk).2 (content_dvd2 x d)
    exact hr _ e0.1 e1.1 e2.1 e0.2 e1.2 e2.2
  · intro hc k h0 h1 h2 q0 q1 q2
    have hk : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp at h0; exact absurd h0 h.x_pos.ne'
      · exact hk
    have d0 := (sq_dvd_powerful_iff h.p0 hk).1 ⟨h0, q0⟩
    have d1 := (sq_dvd_powerful_iff h.p1 hk).1 ⟨h1, q1⟩
    have d2 := (sq_dvd_powerful_iff h.p2 hk).1 ⟨h2, q2⟩
    have : k ∣ content x d := Nat.dvd_gcd (Nat.dvd_gcd d0 d1) d2
    rw [hc] at this
    exact Nat.dvd_one.1 this

/-- `k² ∣ d` for `k` the content. -/
lemma content_sq_dvd {x d : ℕ} (h : ConsecAP x d) :
    content x d ^ 2 ∣ x ∧ content x d ^ 2 ∣ d := by
  have hk := content_pos x d
  have e0 := ((sq_dvd_powerful_iff h.p0 hk).2 (content_dvd0 x d)).1
  have e1 := ((sq_dvd_powerful_iff h.p1 hk).2 (content_dvd1 x d)).1
  exact ⟨e0, (Nat.dvd_add_right e0).1 e1⟩

/-- Reduction: dividing by `k²` gives a reduced consecutive progression. -/
theorem reduce {x d : ℕ} (h : ConsecAP x d) :
    ConsecAP (x / content x d ^ 2) (d / content x d ^ 2) ∧
      Reduced (x / content x d ^ 2) (d / content x d ^ 2) := by
  set k := content x d with hkdef
  have hk := content_pos x d
  have hk2 : 0 < k ^ 2 := by positivity
  obtain ⟨⟨x', hx'⟩, ⟨d', hd'⟩⟩ := content_sq_dvd h
  rw [← hkdef] at hx' hd'
  have ex : x / k ^ 2 = x' := by rw [hx']; exact Nat.mul_div_cancel_left _ hk2
  have ed : d / k ^ 2 = d' := by rw [hd']; exact Nat.mul_div_cancel_left _ hk2
  have e1 : (x + d) / k ^ 2 = x' + d' := by
    rw [hx', hd', ← mul_add]; exact Nat.mul_div_cancel_left _ hk2
  have e2 : (x + 2 * d) / k ^ 2 = x' + 2 * d' := by
    rw [hx', hd', show k ^ 2 * x' + 2 * (k ^ 2 * d') = k ^ 2 * (x' + 2 * d') by ring]
    exact Nat.mul_div_cancel_left _ hk2
  obtain ⟨p0, a0, -⟩ := rep_div h.p0 hk (content_dvd0 x d)
  obtain ⟨p1, a1, -⟩ := rep_div h.p1 hk (content_dvd1 x d)
  obtain ⟨p2, a2, -⟩ := rep_div h.p2 hk (content_dvd2 x d)
  rw [ex, ed]
  rw [ex] at p0 a0; rw [e1] at p1 a1; rw [e2] at p2 a2
  have hc : ConsecAP x' d' := by
    refine ⟨?_, p0, p1, p2, fun n h1 h2 h3 hn => ?_⟩
    · have := h.d_pos; rw [hd'] at this; exact Nat.pos_of_mul_pos_left this
    · refine h.gap (n := n * k ^ 2) ?_ ?_ ?_ (hn.mul_sq hk)
      · rw [hx']; nlinarith
      · rw [hx', hd']; nlinarith
      · rw [hx', hd']; intro he
        apply h3
        have : (n : ℕ) * k ^ 2 = (x' + d') * k ^ 2 := by rw [he]; ring
        exact Nat.eq_of_mul_eq_mul_right hk2 this
  refine ⟨hc, (reduced_iff hc).2 ?_⟩
  unfold content
  rw [a0, a1, a2]
  -- gcd(a₀/k, a₁/k, a₂/k) = 1
  obtain ⟨c0, hc0⟩ := content_dvd0 x d
  obtain ⟨c1, hc1⟩ := content_dvd1 x d
  obtain ⟨c2, hc2⟩ := content_dvd2 x d
  rw [← hkdef] at hc0 hc1 hc2
  rw [hc0, hc1, hc2, Nat.mul_div_cancel_left _ hk, Nat.mul_div_cancel_left _ hk,
    Nat.mul_div_cancel_left _ hk]
  have : k = Nat.gcd (Nat.gcd (k * c0) (k * c1)) (k * c2) := by
    rw [← hc0, ← hc1, ← hc2]; exact hkdef
  rw [Nat.gcd_mul_left, Nat.gcd_mul_left] at this
  have := this.symm
  rw [Nat.mul_eq_left hk.ne'] at this
  exact this

/-- Content after reduction is the original data: `x = k² x'`, `d = k² d'`. -/
lemma reduce_eq {x d : ℕ} (h : ConsecAP x d) :
    x = content x d ^ 2 * (x / content x d ^ 2) ∧ d = content x d ^ 2 * (d / content x d ^ 2) := by
  obtain ⟨h0, h1⟩ := content_sq_dvd h
  exact ⟨(Nat.mul_div_cancel' h0).symm, (Nat.mul_div_cancel' h1).symm⟩

end Erdos938
