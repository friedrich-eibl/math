import Erdos938.Spacing
import Erdos938.Sums

/-!
# Counting reduced progressions in a dyadic block

`blk M` is the set of reduced consecutive progressions `(x, d)` with `M ≤ m = x + d < 2M`.
We show `#blk M ≪ M^{2/5}` by splitting according to the squarefree parts `bᵢ`:

* some `bᵢ > Y = M^{1/5}` (`tail`): a term `a²b³ < 4M` with `b > Y`, at most `≪ √(M/Y)`;
* some pair with `bᵢ, bⱼ ≤ Y`, `bᵢbⱼ > T = M^{1/4}` (`pair`): the ratio `aᵢ/aⱼ` determines the
  progression, and lies in a short interval;
* all pairwise products `≤ T` (`small`): the spacing lemma, `b₀b₁b₂ ≤ T^{3/2}`.
-/

namespace Erdos938

open Finset Real Classical

/-- The `i`-th term. -/
def tm (p : ℕ × ℕ) (i : ℕ) : ℕ := p.1 + i * p.2

/-- The block of reduced consecutive progressions with `M ≤ x + d < 2M`. -/
noncomputable def blk (M : ℕ) : Finset (ℕ × ℕ) :=
  (range (2 * M) ×ˢ range (2 * M)).filter
    (fun p => ConsecAP p.1 p.2 ∧ Reduced p.1 p.2 ∧ M ≤ p.1 + p.2 ∧ p.1 + p.2 < 2 * M)

lemma mem_blk {M : ℕ} {p : ℕ × ℕ} :
    p ∈ blk M ↔ ConsecAP p.1 p.2 ∧ Reduced p.1 p.2 ∧ M ≤ p.1 + p.2 ∧ p.1 + p.2 < 2 * M := by
  unfold blk
  simp only [mem_filter, mem_product, mem_range]
  constructor
  · intro h; exact h.2
  · intro h; exact ⟨⟨by omega, by omega⟩, h⟩

lemma ConsecAP.tm_pow {p : ℕ × ℕ} (h : ConsecAP p.1 p.2) {i : ℕ} (hi : i < 3) :
    Powerful (tm p i) := by
  unfold tm
  interval_cases i
  · simpa using h.p0
  · simpa using h.p1
  · simpa using h.p2

/-- Proportionality from one cross relation between distinct positions. -/
lemma prop_of_cross {p q : ℕ × ℕ} {i j : ℕ} (hij : i ≠ j)
    (h : tm p i * tm q j = tm q i * tm p j) : p.1 * q.2 = q.1 * p.2 := by
  unfold tm at h
  have hz : ((i : ℤ) - j) * ((p.1 : ℤ) * q.2 - q.1 * p.2) = 0 := by
    have : ((p.1 + i * p.2 : ℕ) : ℤ) * ((q.1 + j * q.2 : ℕ) : ℤ) =
        ((q.1 + i * q.2 : ℕ) : ℤ) * ((p.1 + j * p.2 : ℕ) : ℤ) := by exact_mod_cast h
    push_cast at this
    linear_combination -this
  rcases mul_eq_zero.1 hz with h1 | h1
  · exact absurd (by omega : i = j) hij
  · have : ((p.1 * q.2 : ℕ) : ℤ) = ((q.1 * p.2 : ℕ) : ℤ) := by push_cast; linarith
    exact_mod_cast this

lemma cross_of_prop' {p q : ℕ × ℕ} (h : p.1 * q.2 = q.1 * p.2) (i j : ℕ) :
    tm p i * tm q j = tm q i * tm p j := by
  unfold tm
  have : ((p.1 + i * p.2 : ℕ) : ℤ) * ((q.1 + j * q.2 : ℕ) : ℤ) =
      ((q.1 + i * q.2 : ℕ) : ℤ) * ((p.1 + j * p.2 : ℕ) : ℤ) := by
    have h' : ((p.1 : ℤ) * q.2) = q.1 * p.2 := by exact_mod_cast h
    push_cast
    linear_combination ((j : ℤ) - i) * h'
  exact_mod_cast this

/-- Proportional powerful terms with one equal `b` have all `b` equal. -/
lemma rb_eq_of_cross {n n' N N' : ℕ} (hn : Powerful n) (hn' : Powerful n') (hN : Powerful N)
    (hN' : Powerful N') (hb : rb N = rb N') (h : n * N' = n' * N) : rb n = rb n' := by
  have e1 := rep_eq' hn; have e2 := rep_eq' hn'; have e3 := rep_eq' hN; have e4 := rep_eq' hN'
  rw [← hb] at e4
  have key : (ra n * ra N') ^ 2 * rb n ^ 3 = (ra n' * ra N) ^ 2 * rb n' ^ 3 := by
    have hb0 : 0 < rb N ^ 3 := by have := rb_pos N; positivity
    apply Nat.eq_of_mul_eq_mul_right hb0
    calc (ra n * ra N') ^ 2 * rb n ^ 3 * rb N ^ 3 = (ra n ^ 2 * rb n ^ 3) * (ra N' ^ 2 * rb N ^ 3) := by ring
      _ = n * N' := by rw [← e1, ← e4]
      _ = n' * N := h
      _ = (ra n' ^ 2 * rb n' ^ 3) * (ra N ^ 2 * rb N ^ 3) := by rw [← e2, ← e3]
      _ = _ := by ring
  exact (rep_unique (Nat.mul_pos (ra_pos _) (ra_pos _)) (rb_pos _)
    (Nat.mul_pos (ra_pos _) (ra_pos _)) (rb_pos _) (rb_sqf hn) (rb_sqf hn') key).2

/-- Two reduced consecutive progressions that are proportional and share one `b` are equal. -/
theorem eq_of_prop_b {p q : ℕ × ℕ} (hp : ConsecAP p.1 p.2) (hq : ConsecAP q.1 q.2)
    (rp : Reduced p.1 p.2) (rq : Reduced q.1 q.2) (hprop : p.1 * q.2 = q.1 * p.2)
    {i : ℕ} (hi : i < 3) (hb : rb (tm p i) = rb (tm q i)) : p = q := by
  have hb' : ∀ l, l < 3 → rb (tm p l) = rb (tm q l) := by
    intro l hl
    exact rb_eq_of_cross (hp.tm_pow hl) (hq.tm_pow hl) (hp.tm_pow hi) (hq.tm_pow hi) hb
      (cross_of_prop' hprop l i)
  have hb0 := hb' 0 (by norm_num)
  have hb1 := hb' 1 (by norm_num)
  have hb2 := hb' 2 (by norm_num)
  simp only [tm, zero_mul, add_zero, one_mul] at hb0 hb1 hb2
  have e0 := rep_eq' hp.p0; have e1 := rep_eq' hp.p1; have e2 := rep_eq' hp.p2
  have f0 := rep_eq' hq.p0; have f1 := rep_eq' hq.p1; have f2 := rep_eq' hq.p2
  rw [← hb0] at f0; rw [← hb1] at f1; rw [← hb2] at f2
  have c1 := cross_of_prop (rb_pos _) (rb_pos _) e1 f1 e0 f0
    (by have := cross_of_prop' hprop 1 0; simpa [tm] using this)
  have c2 := cross_of_prop (rb_pos _) (rb_pos _) e2 f2 e0 f0
    (by have := cross_of_prop' hprop 2 0; simpa [tm] using this)
  have hk : content p.1 p.2 = content q.1 q.2 := by
    rw [(reduced_iff hp).1 rp, (reduced_iff hq).1 rq]
  obtain ⟨r0, r1, -⟩ := eq_of_cross (ra_pos _) (ra_pos _) c1 c2 hk
  have hx : p.1 = q.1 := by
    calc p.1 = ra p.1 ^ 2 * rb p.1 ^ 3 := e0
      _ = ra q.1 ^ 2 * rb p.1 ^ 3 := by rw [r0]
      _ = q.1 := f0.symm
  have hm : p.1 + p.2 = q.1 + q.2 := by
    calc p.1 + p.2 = ra (p.1 + p.2) ^ 2 * rb (p.1 + p.2) ^ 3 := e1
      _ = ra (q.1 + q.2) ^ 2 * rb (p.1 + p.2) ^ 3 := by rw [r1]
      _ = q.1 + q.2 := f1.symm
  exact Prod.ext hx (by omega)

/-- The bucket takes at most 7 values. -/
lemma bucket_lt {M x d : ℕ} (h : ConsecAP x d) (hm : M ≤ x + d) : bucket M x d < 7 := by
  unfold bucket
  obtain ⟨s, h1, h2, h3⟩ := h.step_bound
  set r := Nat.sqrt M
  have hr : r * r ≤ M := Nat.sqrt_le M
  have hmpos : 0 < x + d := by have := h.d_pos; omega
  have hsr : s * r ≤ x + d := by
    by_contra hc; push Not at hc
    have := Nat.mul_lt_mul'' hc hc
    have : s * r * (s * r) = (s * s) * (r * r) := by ring
    nlinarith
  have hr2 : r ≤ x + d := by nlinarith
  rw [Nat.div_lt_iff_lt_mul hmpos]
  nlinarith

/-- Terms are below `4M`. -/
lemma tm_lt {M : ℕ} {p : ℕ × ℕ} (hp : p ∈ blk M) {i : ℕ} (hi : i < 3) : tm p i < 4 * M := by
  rw [mem_blk] at hp
  unfold tm
  interval_cases i <;> omega

lemma ra_le_tm {n : ℕ} (h : Powerful n) : ra n ≤ n := by
  have e := rep_eq' h
  have h1 := ra_pos n; have h2 := rb_pos n
  calc ra n ≤ ra n ^ 2 * rb n ^ 3 := by
        calc ra n = ra n * 1 * 1 := by ring
          _ ≤ ra n * ra n * rb n ^ 3 := by
            apply Nat.mul_le_mul (Nat.mul_le_mul le_rfl h1) (Nat.one_le_pow _ _ h2)
          _ = _ := by ring
    _ = n := e.symm

lemma rb_le_tm {n : ℕ} (h : Powerful n) : rb n ≤ n := by
  have e := rep_eq' h
  have h1 := ra_pos n; have h2 := rb_pos n
  calc rb n ≤ ra n ^ 2 * rb n ^ 3 := by
        calc rb n = 1 * rb n * 1 := by ring
          _ ≤ ra n ^ 2 * rb n * rb n ^ 2 := by
            apply Nat.mul_le_mul (Nat.mul_le_mul (Nat.one_le_pow _ _ h1) le_rfl)
              (Nat.one_le_pow _ _ h2)
          _ = _ := by ring
    _ = n := e.symm

/-- `a²b³ < 4M` gives `a ≤ 2√M · b^{-3/2}`. -/
lemma a_le_of {a b M : ℕ} (hb : 0 < b) (h : a ^ 2 * b ^ 3 < 4 * M) :
    (a : ℝ) ≤ 2 * Real.sqrt M * (b : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have e : ((a : ℝ) * (b : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (a : ℝ) ^ 2 * (b : ℝ) ^ 3 := by
    rw [mul_pow, ← rpow_natCast ((b : ℝ) ^ (3 / 2 : ℝ)), ← rpow_mul hb'.le]
    norm_num
  have h' : ((a : ℝ) * (b : ℝ) ^ (3 / 2 : ℝ)) ^ 2 ≤ (2 * Real.sqrt M) ^ 2 := by
    rw [e, mul_pow, sq_sqrt (by positivity)]
    have : ((a ^ 2 * b ^ 3 : ℕ) : ℝ) ≤ ((4 * M : ℕ) : ℝ) := by exact_mod_cast h.le
    push_cast at this; linarith
  have h3 : (a : ℝ) * (b : ℝ) ^ (3 / 2 : ℝ) ≤ 2 * Real.sqrt M :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h'
  have hbp : 0 < (b : ℝ) ^ (3 / 2 : ℝ) := by positivity
  rw [rpow_neg hb'.le, ← div_eq_mul_inv, le_div_iff₀ hbp]
  exact h3

/-- **Tail.** Progressions with `bᵢ > M^{1/5}`. -/
theorem card_tail {M : ℕ} (hM : 1 ≤ M) {i : ℕ} (hi : i < 3) :
    (((blk M).filter (fun p => (M : ℝ) ^ (1 / 5 : ℝ) < rb (tm p i))).card : ℝ) ≤
      6 * (M : ℝ) ^ (2 / 5 : ℝ) := by
  set Y : ℝ := (M : ℝ) ^ (1 / 5 : ℝ)
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hY1 : 1 ≤ Y := one_le_rpow hM' (by norm_num)
  set U := ((Icc 1 (4 * M)) ×ˢ (Icc 1 (4 * M))).filter
    (fun ab : ℕ × ℕ => Y < ab.2 ∧ ab.1 ^ 2 * ab.2 ^ 3 < 4 * M)
  have h1 : ((blk M).filter (fun p => Y < rb (tm p i))).card ≤ U.card := by
    apply card_le_card_of_injOn (fun p => (ra (tm p i), rb (tm p i)))
    · intro p hp
      simp only [coe_filter, Set.mem_ofPred_eq] at hp
      have hpw := ((mem_blk.1 hp.1).1).tm_pow hi
      have hlt := tm_lt hp.1 hi
      have e := rep_eq' hpw
      simp only [U, coe_filter, mem_product, mem_Icc, Set.mem_ofPred_eq]
      refine ⟨⟨⟨ra_pos _, by linarith [ra_le_tm hpw]⟩, ⟨rb_pos _, by linarith [rb_le_tm hpw]⟩⟩,
        hp.2, by rw [← e]; exact hlt⟩
    · intro p hp q hq hpq
      simp only [coe_filter, Set.mem_ofPred_eq] at hp hq
      simp only [Prod.mk.injEq] at hpq
      have hp' := (mem_blk.1 hp.1).1
      have hq' := (mem_blk.1 hq.1).1
      have e1 := rep_eq' (hp'.tm_pow hi)
      have e2 := rep_eq' (hq'.tm_pow hi)
      have : tm p i = tm q i := by rw [e1, e2, hpq.1, hpq.2]
      obtain ⟨a, b⟩ := eq_of_term hi hp' hq' this
      exact Prod.ext a b
  -- fiberwise over b
  have h2 : (U.card : ℝ) ≤ ∑ b ∈ (Icc 1 (4 * M)).filter (fun b : ℕ => Y < b),
      2 * Real.sqrt M * (b : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := (Icc 1 (4 * M)).filter (fun b : ℕ => Y < b))]
    · push_cast
      apply sum_le_sum
      intro b hb
      simp only [mem_filter, mem_Icc] at hb
      calc ((U.filter (fun ab => ab.2 = b)).card : ℝ)
          ≤ (((Icc 1 (4 * M)).filter (fun a : ℕ => (a : ℝ) ≤
              2 * Real.sqrt M * (b : ℝ) ^ (-(3 / 2 : ℝ)))).card : ℝ) := by
            norm_cast
            apply card_le_card_of_injOn Prod.fst
            · intro ab hab
              simp only [U, coe_filter, mem_filter, mem_product, mem_Icc, Set.mem_ofPred_eq] at hab
              simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq]
              refine ⟨hab.1.1.1, ?_⟩
              have := hab.1.2.2
              rw [hab.2] at this
              exact a_le_of (by omega) this
            · intro ab hab cd hcd h
              simp only [U, coe_filter, mem_filter, Set.mem_ofPred_eq] at hab hcd
              exact Prod.ext h (hab.2.trans hcd.2.symm)
        _ ≤ _ := card_le_real _ (by positivity)
    · intro ab hab
      simp only [U, coe_filter, mem_filter, mem_product, mem_Icc, Set.mem_ofPred_eq] at hab
      simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq]
      exact ⟨hab.1.2, hab.2.1⟩
  -- the tail sum
  set n := ⌊Y⌋₊
  have hn1 : 1 ≤ n := Nat.le_floor (by exact_mod_cast hY1)
  have hnY : Y / 2 ≤ n := by
    have := Nat.lt_floor_add_one Y
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    linarith
  have h3 : ∑ b ∈ (Icc 1 (4 * M)).filter (fun b : ℕ => Y < b), (b : ℝ) ^ (-(3 / 2 : ℝ)) ≤
      ∑ b ∈ Ioc n (4 * M), (b : ℝ) ^ (-(3 / 2 : ℝ)) := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro b hb
      simp only [mem_filter, mem_Icc] at hb
      simp only [mem_Ioc]
      exact ⟨(Nat.floor_lt (by positivity)).2 hb.2, hb.1.2⟩
    · intros; positivity
  have h4 := tail_rpow_le (s := 3 / 2) (by norm_num) (by norm_num) hn1 (4 * M)
  have hn' : (n : ℝ) ^ (1 - 3 / 2 : ℝ) ≤ Real.sqrt 2 * (M : ℝ) ^ (-(1 / 10 : ℝ)) := by
    rw [show (1 - 3 / 2 : ℝ) = -(1 / 2) by norm_num]
    have hY2 : (0 : ℝ) < Y / 2 := by linarith
    calc (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (Y / 2) ^ (-(1 / 2 : ℝ)) :=
          rpow_le_rpow_of_nonpos hY2 hnY (by norm_num)
      _ = Real.sqrt 2 * (M : ℝ) ^ (-(1 / 10 : ℝ)) := by
          rw [div_rpow (by positivity) (by norm_num), rpow_neg (by norm_num : (0:ℝ) ≤ 2),
            div_inv_eq_mul, ← sqrt_eq_rpow, mul_comm]
          congr 1
          simp only [Y]
          rw [← rpow_mul (by positivity)]; norm_num
  have hsq : Real.sqrt M = (M : ℝ) ^ (1 / 2 : ℝ) := sqrt_eq_rpow _
  have hfin : 2 * Real.sqrt M * (Real.sqrt 2 * (M : ℝ) ^ (-(1 / 10 : ℝ)) / (3 / 2 - 1)) ≤
      6 * (M : ℝ) ^ (2 / 5 : ℝ) := by
    have e : Real.sqrt M * (M : ℝ) ^ (-(1 / 10 : ℝ)) = (M : ℝ) ^ (2 / 5 : ℝ) := by
      rw [hsq, ← rpow_add (by positivity)]; norm_num
    have hs2 : Real.sqrt 2 ≤ 1.5 := by
      rw [sqrt_le_left (by norm_num)]; norm_num
    have : 0 ≤ (M : ℝ) ^ (2 / 5 : ℝ) := by positivity
    calc 2 * Real.sqrt M * (Real.sqrt 2 * (M : ℝ) ^ (-(1 / 10 : ℝ)) / (3 / 2 - 1))
        = 4 * Real.sqrt 2 * (Real.sqrt M * (M : ℝ) ^ (-(1 / 10 : ℝ))) := by ring
      _ ≤ 6 * (M : ℝ) ^ (2 / 5 : ℝ) := by rw [e]; nlinarith
  calc _ ≤ (U.card : ℝ) := by exact_mod_cast h1
    _ ≤ _ := h2
    _ = 2 * Real.sqrt M * ∑ b ∈ (Icc 1 (4 * M)).filter (fun b : ℕ => Y < b),
          (b : ℝ) ^ (-(3 / 2 : ℝ)) := by rw [mul_sum]
    _ ≤ 2 * Real.sqrt M * ((n : ℝ) ^ (1 - 3 / 2 : ℝ) / (3 / 2 - 1)) := by
        apply mul_le_mul_of_nonneg_left (h3.trans h4) (by positivity)
    _ ≤ 2 * Real.sqrt M * (Real.sqrt 2 * (M : ℝ) ^ (-(1 / 10 : ℝ)) / (3 / 2 - 1)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact div_le_div_of_nonneg_right hn' (by norm_num)
    _ ≤ _ := hfin

/-- Ratios of terms are close to `1`. -/
lemma tm_ratio {M : ℕ} (hM : 36 ≤ M) {p : ℕ × ℕ} (hp : p ∈ blk M) {i j : ℕ} (hi : i < 3)
    (hj : j < 3) : |(tm p i : ℝ) / tm p j - 1| ≤ 12 / Real.sqrt M := by
  obtain ⟨hc, -, hm, hm2⟩ := mem_blk.1 hp
  have h2d := hc.two_d_le (by omega)
  have hd3 := hc.step_real
  have hx := hc.x_pos
  set x := p.1; set d := p.2
  have hxr : ((x + d : ℕ) : ℝ) ≤ 2 * x := by
    have : ((2 * d : ℕ) : ℝ) ≤ ((x + d : ℕ) : ℝ) := by exact_mod_cast h2d
    push_cast at this ⊢; linarith
  have hti : (x : ℝ) ≤ tm p i ∧ (tm p i : ℝ) ≤ x + 2 * d := by
    unfold tm; push_cast
    have : (i : ℝ) ≤ 2 := by exact_mod_cast (show i ≤ 2 by omega)
    constructor <;> nlinarith [(d.cast_nonneg : (0:ℝ) ≤ d), (i.cast_nonneg : (0:ℝ) ≤ i)]
  have htj : (x : ℝ) ≤ tm p j ∧ (tm p j : ℝ) ≤ x + 2 * d := by
    unfold tm; push_cast
    have : (j : ℝ) ≤ 2 := by exact_mod_cast (show j ≤ 2 by omega)
    constructor <;> nlinarith [(d.cast_nonneg : (0:ℝ) ≤ d), (j.cast_nonneg : (0:ℝ) ≤ j)]
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx
  have htj0 : (0 : ℝ) < tm p j := by linarith
  have hmM : Real.sqrt M ≤ Real.sqrt ((x + d : ℕ) : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hm)
  have hM0 : 0 < Real.sqrt M := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < M by omega))
  have ecast : ((x + d : ℕ) : ℝ) = (x : ℝ) + d := by push_cast; ring
  rw [ecast] at hmM hxr
  set sm := Real.sqrt ((x : ℝ) + d)
  have hsm2 : sm * sm = (x : ℝ) + d := Real.mul_self_sqrt (by positivity)
  rw [div_sub_one htj0.ne', abs_div, abs_of_pos htj0, div_le_div_iff₀ htj0 hM0]
  have h1 : |(tm p i : ℝ) - tm p j| ≤ 2 * d := by rw [abs_le]; constructor <;> linarith
  -- |tᵢ - tⱼ| √M ≤ 2d √m ≤ 6 m ≤ 12 x ≤ 12 tⱼ
  calc |(tm p i : ℝ) - tm p j| * Real.sqrt M ≤ 2 * d * sm := by
        apply mul_le_mul h1 hmM (by positivity) (by positivity)
    _ ≤ 2 * (3 * sm) * sm := by
        apply mul_le_mul_of_nonneg_right _ (by positivity); linarith
    _ = 6 * (sm * sm) := by ring
    _ = 6 * ((x : ℝ) + d) := by rw [hsm2]
    _ ≤ 12 * tm p j := by linarith

/-- The ratio `A/B` is close to `z = c^{3/2} b^{-3/2}`. -/
lemma ratio_close {A B b c ni nj η : ℝ} (hA : 0 < A) (hB : 0 < B) (hb : 0 < b) (hc : 0 < c)
    (hnj : 0 < nj) (hni' : ni = A ^ 2 * b ^ 3) (hnj' : nj = B ^ 2 * c ^ 3)
    (hρ : |ni / nj - 1| ≤ η) :
    |A / B - c ^ (3 / 2 : ℝ) * b ^ (-(3 / 2 : ℝ))| ≤ η * (c ^ (3 / 2 : ℝ) * b ^ (-(3 / 2 : ℝ))) := by
  set z := c ^ (3 / 2 : ℝ) * b ^ (-(3 / 2 : ℝ))
  have hz : 0 < z := by positivity
  have hc2 : (c ^ (3 / 2 : ℝ)) ^ 2 = c ^ 3 := by
    rw [← rpow_natCast, ← rpow_mul hc.le]; norm_num
  have hb2 : (b ^ (3 / 2 : ℝ)) ^ 2 = b ^ 3 := by
    rw [← rpow_natCast, ← rpow_mul hb.le]; norm_num
  have hz2 : z ^ 2 = c ^ 3 / b ^ 3 := by
    simp only [z]
    rw [mul_pow, rpow_neg hb.le, inv_pow, hc2, hb2, div_eq_mul_inv]
  set q := A / B
  have hq : 0 < q := div_pos hA hB
  have hq2 : q ^ 2 = (ni / nj) * z ^ 2 := by
    rw [hz2, hni', hnj']; simp only [q]; field_simp
  have key : |q - z| * (q + z) = z ^ 2 * |ni / nj - 1| := by
    rw [← abs_of_pos (by linarith : 0 < q + z), ← abs_mul,
      show (q - z) * (q + z) = q ^ 2 - z ^ 2 by ring, hq2,
      show ni / nj * z ^ 2 - z ^ 2 = z ^ 2 * (ni / nj - 1) by ring, abs_mul,
      abs_of_pos (by positivity : 0 < z ^ 2)]
  have h1 : |q - z| * z ≤ |q - z| * (q + z) :=
    mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have h2 : |q - z| * z ≤ z ^ 2 * η := by
    rw [key] at h1; exact h1.trans (mul_le_mul_of_nonneg_left hρ (by positivity))
  have : |q - z| ≤ z * η := by
    rw [sq, mul_assoc] at h2
    exact le_of_mul_le_mul_right (by linarith) hz
  linarith

/-- Fibre bound for the pair count. -/
lemma card_pair_fibre {M : ℕ} (hM : 36 ≤ M) {i j : ℕ} (hij : i ≠ j) (hi : i < 3) (hj : j < 3)
    {b c : ℕ} (hb : 0 < b) (hc : 0 < c) :
    (((blk M).filter (fun p => rb (tm p i) = b ∧ rb (tm p j) = c)).card : ℝ) ≤
      96 * Real.sqrt M * ((b * c : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) + 1 := by
  set S := (blk M).filter (fun p => rb (tm p i) = b ∧ rb (tm p j) = c)
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hM0 : 0 < Real.sqrt M := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < M by omega))
  set z : ℝ := (c : ℝ) ^ (3 / 2 : ℝ) * (b : ℝ) ^ (-(3 / 2 : ℝ))
  set η : ℝ := 12 / Real.sqrt M
  set Q : ℝ := 2 * Real.sqrt M * (c : ℝ) ^ (-(3 / 2 : ℝ))
  have hz : 0 < z := by positivity
  have hη : 0 < η := by positivity
  have hS := card_le_of_ratios S (fun p => ra (tm p i)) (fun p => ra (tm p j))
    (Q := Q) (lo := z - η * z) (ℓ := 2 * η * z) (by positivity)
    (by
      intro p hp
      simp only [S, mem_filter] at hp
      have hpw := ((mem_blk.1 hp.1).1).tm_pow hj
      refine ⟨ra_pos _, a_le_of hc ?_⟩
      rw [← hp.2.2, ← rep_eq' hpw]; exact tm_lt hp.1 hj)
    (by
      intro p hp
      simp only [S, mem_filter] at hp
      have hc0 := (mem_blk.1 hp.1).1
      have hpi := hc0.tm_pow hi
      have hpj := hc0.tm_pow hj
      have hr := tm_ratio hM hp.1 hi hj
      have hcl := ratio_close (A := ra (tm p i)) (B := ra (tm p j)) (b := b) (c := c)
        (ni := tm p i) (nj := tm p j) (η := η) (by exact_mod_cast ra_pos _)
        (by exact_mod_cast ra_pos _) hb' hc' (by exact_mod_cast hpj.pos)
        (by rw [← hp.2.1]; exact_mod_cast rep_eq' hpi)
        (by rw [← hp.2.2]; exact_mod_cast rep_eq' hpj) hr
      rw [abs_le] at hcl
      constructor <;> linarith)
    (by
      intro p hp q hq hpq
      simp only [S, mem_filter] at hp hq
      have hcp := (mem_blk.1 hp.1).1
      have hcq := (mem_blk.1 hq.1).1
      have hA := ra_pos (tm p j); have hB := ra_pos (tm q j)
      rw [div_eq_div_iff (by exact_mod_cast hA.ne') (by exact_mod_cast hB.ne')] at hpq
      have hn : ra (tm p i) * ra (tm q j) = ra (tm q i) * ra (tm p j) := by exact_mod_cast hpq
      have hcross : tm p i * tm q j = tm q i * tm p j := by
        rw [rep_eq' (hcp.tm_pow hi), rep_eq' (hcq.tm_pow hj), rep_eq' (hcq.tm_pow hi),
          rep_eq' (hcp.tm_pow hj), hp.2.1, hp.2.2, hq.2.1, hq.2.2]
        calc ra (tm p i) ^ 2 * b ^ 3 * (ra (tm q j) ^ 2 * c ^ 3)
            = (ra (tm p i) * ra (tm q j)) ^ 2 * b ^ 3 * c ^ 3 := by ring
          _ = (ra (tm q i) * ra (tm p j)) ^ 2 * b ^ 3 * c ^ 3 := by rw [hn]
          _ = _ := by ring
      exact eq_of_prop_b hcp hcq (mem_blk.1 hp.1).2.1 (mem_blk.1 hq.1).2.1
        (prop_of_cross hij hcross) hi (hp.2.1.trans hq.2.1.symm))
  calc (S.card : ℝ) ≤ 2 * η * z * Q ^ 2 + 1 := hS
    _ = 96 * Real.sqrt M * ((b * c : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) + 1 := by
        congr 1
        simp only [η, z, Q]
        push_cast
        rw [mul_rpow hb'.le hc'.le]
        have e1 : ((c : ℝ) ^ (-(3 / 2 : ℝ))) ^ 2 = (c : ℝ) ^ (-(3 / 2 : ℝ)) * (c : ℝ) ^ (-(3 / 2 : ℝ)) := sq _
        have e2 : (c : ℝ) ^ (3 / 2 : ℝ) * (c : ℝ) ^ (-(3 / 2 : ℝ)) = 1 := by
          rw [← rpow_add hc']; norm_num
        have e3 : Real.sqrt M ^ 2 = M := sq_sqrt (by positivity)
        field_simp
        rw [mul_assoc, e2]; norm_num

/-- **Pairs.** Progressions with `bᵢ, bⱼ ≤ M^{1/5}` and `bᵢbⱼ > M^{1/4}`. -/
theorem card_pair {M : ℕ} (hM : 36 ≤ M) {i j : ℕ} (hij : i ≠ j) (hi : i < 3) (hj : j < 3) :
    (((blk M).filter (fun p => (rb (tm p i) : ℝ) ≤ (M : ℝ) ^ (1 / 5 : ℝ) ∧
        (rb (tm p j) : ℝ) ≤ (M : ℝ) ^ (1 / 5 : ℝ) ∧
        (M : ℝ) ^ (1 / 4 : ℝ) < ((rb (tm p i) * rb (tm p j) : ℕ) : ℝ))).card : ℝ) ≤
      11617 * (M : ℝ) ^ (2 / 5 : ℝ) := by
  set Y : ℝ := (M : ℝ) ^ (1 / 5 : ℝ)
  set T : ℝ := (M : ℝ) ^ (1 / 4 : ℝ)
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  have hT : 0 < T := by positivity
  set N := ⌊Y⌋₊
  set P := (blk M).filter (fun p => (rb (tm p i) : ℝ) ≤ Y ∧ (rb (tm p j) : ℝ) ≤ Y ∧
        T < ((rb (tm p i) * rb (tm p j) : ℕ) : ℝ))
  set g : ℕ × ℕ → ℝ := fun bc => if T < ((bc.1 * bc.2 : ℕ) : ℝ) then
    96 * Real.sqrt M * ((bc.1 * bc.2 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) + 1 else 0
  have h1 : (P.card : ℝ) ≤ ∑ bc ∈ Icc 1 N ×ˢ Icc 1 N, g bc := by
    rw [card_eq_sum_card_fiberwise (f := fun p => (rb (tm p i), rb (tm p j)))
      (t := Icc 1 N ×ˢ Icc 1 N)]
    · push_cast
      apply sum_le_sum
      intro bc hbc
      simp only [mem_product, mem_Icc] at hbc
      simp only [g]
      split_ifs with hT'
      · calc ((P.filter (fun p => (rb (tm p i), rb (tm p j)) = bc)).card : ℝ)
            ≤ (((blk M).filter (fun p => rb (tm p i) = bc.1 ∧ rb (tm p j) = bc.2)).card : ℝ) := by
              norm_cast; apply card_le_card
              intro p hp
              simp only [P, mem_filter] at hp ⊢
              refine ⟨hp.1.1, ?_, ?_⟩ <;> rw [← hp.2]
          _ ≤ _ := card_pair_fibre hM hij hi hj (by omega) (by omega)
      · norm_cast
        rw [Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
        intro p hp hpb
        simp only [P, mem_filter] at hp
        apply hT'
        rw [← hpb]; exact hp.2.2.2
    · intro p hp
      simp only [P, coe_filter, Set.mem_ofPred_eq] at hp
      simp only [coe_product, coe_Icc, Set.mem_prod, Set.mem_Icc]
      exact ⟨⟨rb_pos _, Nat.le_floor hp.2.1⟩, ⟨rb_pos _, Nat.le_floor hp.2.2.1⟩⟩
  have h2 : ∀ bc ∈ Icc 1 N ×ˢ Icc 1 N, g bc ≤
      1 + 96 * Real.sqrt M * T ^ (-(2 / 5 : ℝ)) *
        ((bc.1 : ℝ) ^ (-(11 / 10 : ℝ)) * (bc.2 : ℝ) ^ (-(11 / 10 : ℝ))) := by
    intro bc hbc
    simp only [mem_product, mem_Icc] at hbc
    have hb : (0 : ℝ) < bc.1 := by exact_mod_cast (show 0 < bc.1 by omega)
    have hc : (0 : ℝ) < bc.2 := by exact_mod_cast (show 0 < bc.2 by omega)
    simp only [g]
    split_ifs with hT'
    · have hbc0 : (0 : ℝ) < ((bc.1 * bc.2 : ℕ) : ℝ) := by push_cast; positivity
      have e : ((bc.1 * bc.2 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) =
          ((bc.1 * bc.2 : ℕ) : ℝ) ^ (-(11 / 10 : ℝ)) * ((bc.1 * bc.2 : ℕ) : ℝ) ^ (-(2 / 5 : ℝ)) := by
        rw [← rpow_add hbc0]; norm_num
      have h3 : ((bc.1 * bc.2 : ℕ) : ℝ) ^ (-(2 / 5 : ℝ)) ≤ T ^ (-(2 / 5 : ℝ)) :=
        rpow_le_rpow_of_nonpos hT hT'.le (by norm_num)
      have e2 : ((bc.1 * bc.2 : ℕ) : ℝ) ^ (-(11 / 10 : ℝ)) =
          (bc.1 : ℝ) ^ (-(11 / 10 : ℝ)) * (bc.2 : ℝ) ^ (-(11 / 10 : ℝ)) := by
        push_cast; rw [mul_rpow hb.le hc.le]
      rw [e, ← e2]
      have : 0 ≤ ((bc.1 * bc.2 : ℕ) : ℝ) ^ (-(11 / 10 : ℝ)) := by positivity
      have h4 := mul_le_mul_of_nonneg_left h3 this
      have : 0 ≤ Real.sqrt M := Real.sqrt_nonneg _
      nlinarith
    · positivity
  have hZ := sum_rpow_le_Z (s := 11 / 10) (by norm_num) (by norm_num) N
  have hZ' : Z (11 / 10) = 11 := by unfold Z; norm_num
  have hN : (N : ℝ) ≤ Y := Nat.floor_le (by positivity)
  have hS2 : ∑ bc ∈ Icc 1 N ×ˢ Icc 1 N,
      ((bc.1 : ℝ) ^ (-(11 / 10 : ℝ)) * (bc.2 : ℝ) ^ (-(11 / 10 : ℝ))) ≤ 121 := by
    rw [sum_product]; simp only
    rw [← sum_mul_sum]
    have h0 : 0 ≤ ∑ k ∈ Icc 1 N, (k : ℝ) ^ (-(11 / 10 : ℝ)) := sum_nonneg fun _ _ => by positivity
    rw [hZ'] at hZ
    nlinarith
  have hY2 : Y ^ 2 = (M : ℝ) ^ (2 / 5 : ℝ) := by
    simp only [Y]; rw [← rpow_natCast, ← rpow_mul (by positivity)]; norm_num
  have hMT : Real.sqrt M * T ^ (-(2 / 5 : ℝ)) = (M : ℝ) ^ (2 / 5 : ℝ) := by
    simp only [T]
    rw [sqrt_eq_rpow, ← rpow_mul (by positivity), ← rpow_add (by positivity)]; norm_num
  calc (P.card : ℝ) ≤ ∑ bc ∈ Icc 1 N ×ˢ Icc 1 N, g bc := h1
    _ ≤ ∑ bc ∈ Icc 1 N ×ˢ Icc 1 N, (1 + 96 * Real.sqrt M * T ^ (-(2 / 5 : ℝ)) *
        ((bc.1 : ℝ) ^ (-(11 / 10 : ℝ)) * (bc.2 : ℝ) ^ (-(11 / 10 : ℝ)))) := sum_le_sum h2
    _ = (N : ℝ) ^ 2 + 96 * (Real.sqrt M * T ^ (-(2 / 5 : ℝ))) * ∑ bc ∈ Icc 1 N ×ˢ Icc 1 N,
        ((bc.1 : ℝ) ^ (-(11 / 10 : ℝ)) * (bc.2 : ℝ) ^ (-(11 / 10 : ℝ))) := by
        rw [sum_add_distrib, ← mul_sum]; simp [card_product]; ring
    _ ≤ Y ^ 2 + 96 * (M : ℝ) ^ (2 / 5 : ℝ) * 121 := by
        rw [hMT]
        have : (0 : ℝ) ≤ (M : ℝ) ^ (2 / 5 : ℝ) := by positivity
        have : (N : ℝ) ^ 2 ≤ Y ^ 2 := pow_le_pow_left₀ (by positivity) hN 2
        nlinarith
    _ = 11617 * (M : ℝ) ^ (2 / 5 : ℝ) := by rw [hY2]; ring

/-- **Small products.** All pairwise products `bᵢbⱼ ≤ M^{1/4}`: spacing lemma. -/
theorem card_small {M : ℕ} (hM : 36 ≤ M) :
    (((blk M).filter (fun p => ((rb (tm p 0) * rb (tm p 1) : ℕ) : ℝ) ≤ (M : ℝ) ^ (1 / 4 : ℝ) ∧
        ((rb (tm p 0) * rb (tm p 2) : ℕ) : ℝ) ≤ (M : ℝ) ^ (1 / 4 : ℝ) ∧
        ((rb (tm p 1) * rb (tm p 2) : ℕ) : ℝ) ≤ (M : ℝ) ^ (1 / 4 : ℝ))).card : ℝ) ≤
      28672 * (M : ℝ) ^ (2 / 5 : ℝ) := by
  set T : ℝ := (M : ℝ) ^ (1 / 4 : ℝ)
  have hT : 0 < T := by positivity
  set V : ℝ := T ^ (3 / 2 : ℝ)
  set Trip := (Icc 1 (4 * M) ×ˢ Icc 1 (4 * M) ×ˢ Icc 1 (4 * M)).filter
      (fun q : ℕ × ℕ × ℕ => ((q.1 * q.2.1 * q.2.2 : ℕ) : ℝ) ≤ V)
  set Sm := (blk M).filter (fun p => ((rb (tm p 0) * rb (tm p 1) : ℕ) : ℝ) ≤ T ∧
        ((rb (tm p 0) * rb (tm p 2) : ℕ) : ℝ) ≤ T ∧ ((rb (tm p 1) * rb (tm p 2) : ℕ) : ℝ) ≤ T)
  have h1 : Sm.card ≤ (Trip ×ˢ range 7).card := by
    apply card_le_card_of_injOn
      (fun p => ((rb (tm p 0), rb (tm p 1), rb (tm p 2)), bucket M p.1 p.2))
    · intro p hp
      simp only [Sm, coe_filter, Set.mem_ofPred_eq] at hp
      have hb := mem_blk.1 hp.1
      simp only [Trip, coe_product, coe_filter, coe_range, Set.mem_prod, Set.mem_ofPred_eq,
        mem_product, mem_Icc, Set.mem_Iio]
      refine ⟨⟨⟨⟨rb_pos _, ?_⟩, ⟨rb_pos _, ?_⟩, ⟨rb_pos _, ?_⟩⟩, ?_⟩, ?_⟩
      · linarith [rb_le_tm (hb.1.tm_pow (i := 0) (by norm_num)), tm_lt hp.1 (i := 0) (by norm_num)]
      · linarith [rb_le_tm (hb.1.tm_pow (i := 1) (by norm_num)), tm_lt hp.1 (i := 1) (by norm_num)]
      · linarith [rb_le_tm (hb.1.tm_pow (i := 2) (by norm_num)), tm_lt hp.1 (i := 2) (by norm_num)]
      · obtain ⟨q1, q2, q3⟩ := hp.2
        set B := ((rb (tm p 0) * rb (tm p 1) * rb (tm p 2) : ℕ) : ℝ)
        have hB : 0 ≤ B := by positivity
        have hsq : B ^ 2 ≤ V ^ 2 := by
          have e : B ^ 2 = ((rb (tm p 0) * rb (tm p 1) : ℕ) : ℝ) *
              ((rb (tm p 0) * rb (tm p 2) : ℕ) : ℝ) * ((rb (tm p 1) * rb (tm p 2) : ℕ) : ℝ) := by
            simp only [B]; push_cast; ring
          have eV : V ^ 2 = T * T * T := by
            simp only [V]; rw [← rpow_natCast, ← rpow_mul hT.le]; norm_num
            rw [← rpow_natCast]; norm_num; ring
          rw [e, eV]
          apply mul_le_mul (mul_le_mul q1 q2 (by positivity) hT.le) q3 (by positivity)
            (by positivity)
        exact (pow_le_pow_iff_left₀ hB (by positivity) two_ne_zero).1 hsq
      · exact bucket_lt hb.1 hb.2.2.1
    · intro p hp q hq hpq
      simp only [Sm, coe_filter, Set.mem_ofPred_eq] at hp hq
      simp only [Prod.mk.injEq] at hpq
      obtain ⟨⟨e0, e1, e2⟩, ej⟩ := hpq
      have bp := mem_blk.1 hp.1
      have bq := mem_blk.1 hq.1
      simp only [tm, zero_mul, add_zero, one_mul] at e0 e1 e2
      have hk : content p.1 p.2 = content q.1 q.2 := by
        rw [(reduced_iff bp.1).1 bp.2.1, (reduced_iff bq.1).1 bq.2.1]
      obtain ⟨h1, h2⟩ := spacing hM bp.1 bq.1 bp.2.2.1 bp.2.2.2 bq.2.2.1 bq.2.2.2 e0 e1 e2 hk ej
      exact Prod.ext h1 h2
  have h2 := card_triple_le (s := 16 / 15) (by norm_num) (by norm_num) (4 * M) (V := V) (by positivity)
  have hZ : Z (16 / 15) = 16 := by unfold Z; norm_num
  have hV : V ^ (16 / 15 : ℝ) = (M : ℝ) ^ (2 / 5 : ℝ) := by
    simp only [V, T]; rw [← rpow_mul (by positivity), ← rpow_mul (by positivity)]; norm_num
  rw [hZ, hV] at h2
  calc (Sm.card : ℝ) ≤ ((Trip ×ˢ range 7).card : ℝ) := by exact_mod_cast h1
    _ = (Trip.card : ℝ) * 7 := by rw [card_product, card_range]; push_cast; ring
    _ ≤ (M : ℝ) ^ (2 / 5 : ℝ) * 16 ^ 3 * 7 := by
        apply mul_le_mul_of_nonneg_right h2 (by norm_num)
    _ = 28672 * (M : ℝ) ^ (2 / 5 : ℝ) := by ring

end Erdos938
