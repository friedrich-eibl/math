import Erdos938.Statement

/-!
# Powerful numbers as `a²b³`

Every powerful number is uniquely `a²b³` with `b` squarefree. We record this
representation, the characterisation `k² ∣ n ∧ n/k² powerful ↔ k ∣ a`, and basic closure facts.
-/

namespace Erdos938

open Finset Classical

lemma Powerful.pos {n : ℕ} (h : Powerful n) : 0 < n := h.1

lemma Powerful.ne_zero {n : ℕ} (h : Powerful n) : n ≠ 0 := h.1.ne'

lemma powerful_one : Powerful 1 := ⟨one_pos, by simp⟩

lemma Powerful.sq_dvd {n p : ℕ} (h : Powerful n) (hp : p.Prime) (hd : p ∣ n) : p ^ 2 ∣ n :=
  h.2 p (Nat.mem_primeFactors.2 ⟨hp, hd, h.ne_zero⟩)

lemma Powerful.two_le_fact {n p : ℕ} (h : Powerful n) (hp : p.Prime) (hd : p ∣ n) :
    2 ≤ n.factorization p :=
  (hp.pow_dvd_iff_le_factorization h.ne_zero).1 (h.sq_dvd hp hd)

lemma powerful_of_fact {n : ℕ} (hn : 0 < n)
    (h : ∀ p, p.Prime → p ∣ n → 2 ≤ n.factorization p) : Powerful n := by
  refine ⟨hn, fun p hp => ?_⟩
  rw [Nat.mem_primeFactors] at hp
  exact (hp.1.pow_dvd_iff_le_factorization hn.ne').2 (h p hp.1 hp.2.1)

lemma powerful_iff_fact {n : ℕ} (hn : 0 < n) :
    Powerful n ↔ ∀ p, p.Prime → p ∣ n → 2 ≤ n.factorization p :=
  ⟨fun h p hp hd => h.two_le_fact hp hd, powerful_of_fact hn⟩

/-- Squares times cubes are powerful. -/
lemma powerful_sq_mul_cube {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : Powerful (a ^ 2 * b ^ 3) := by
  refine ⟨by positivity, fun p hp => ?_⟩
  rw [Nat.mem_primeFactors] at hp
  obtain ⟨hp, hd, -⟩ := hp
  rcases (Nat.Prime.dvd_mul hp).1 hd with h | h
  · exact Dvd.dvd.mul_right (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h) 2) _
  · have := hp.dvd_of_dvd_pow h
    exact Dvd.dvd.mul_left ((pow_dvd_pow_of_dvd this 2).trans (pow_dvd_pow b (by norm_num))) _

lemma powerful_sq {s : ℕ} (hs : 0 < s) : Powerful (s ^ 2) := by
  simpa using powerful_sq_mul_cube hs one_pos

/-- Powerful times a square is powerful. -/
lemma Powerful.mul_sq {n k : ℕ} (h : Powerful n) (hk : 0 < k) : Powerful (n * k ^ 2) := by
  refine ⟨Nat.mul_pos h.pos (by positivity), fun p hp => ?_⟩
  rw [Nat.mem_primeFactors] at hp
  obtain ⟨hp, hd, -⟩ := hp
  rcases (Nat.Prime.dvd_mul hp).1 hd with h' | h'
  · exact Dvd.dvd.mul_right (h.sq_dvd hp h') _
  · exact Dvd.dvd.mul_left (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h') 2) _

/-- The gcd of two powerful numbers is powerful. -/
lemma Powerful.gcd {m n : ℕ} (hm : Powerful m) (hn : Powerful n) : Powerful (Nat.gcd m n) := by
  have hg : 0 < Nat.gcd m n := Nat.gcd_pos_of_pos_left _ hm.pos
  refine ⟨hg, fun p hp => ?_⟩
  rw [Nat.mem_primeFactors] at hp
  obtain ⟨hp, hd, -⟩ := hp
  exact Nat.dvd_gcd (hm.sq_dvd hp (hd.trans (Nat.gcd_dvd_left _ _)))
    (hn.sq_dvd hp (hd.trans (Nat.gcd_dvd_right _ _)))

/-! ### Existence and uniqueness of the representation -/

theorem exists_rep {n : ℕ} (h : Powerful n) :
    ∃ a b, 0 < a ∧ 0 < b ∧ Squarefree b ∧ n = a ^ 2 * b ^ 3 := by
  obtain ⟨t, s, ht, hs, hst, hsq⟩ := Nat.sq_mul_squarefree_of_pos h.pos
  -- n = s² t with t squarefree; every prime of t divides s.
  have hts : t ∣ s := by
    rw [← Nat.prod_primeFactors_of_squarefree hsq]
    refine Finset.prod_primes_dvd s (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime)
      (fun p hp => ?_)
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hpt := Nat.dvd_of_mem_primeFactors hp
    have h2 := h.two_le_fact hp' (hpt.trans (hst ▸ dvd_mul_left t _))
    rw [← hst, Nat.factorization_mul (by positivity) ht.ne', Nat.factorization_pow] at h2
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at h2
    have h1 := hsq.natFactorization_le_one p
    have : 1 ≤ s.factorization p := by omega
    exact Nat.dvd_of_factorization_pos (by omega)
  obtain ⟨a, rfl⟩ := hts
  refine ⟨a, t, Nat.pos_of_mul_pos_left hs, ht, hsq, ?_⟩
  rw [← hst]; ring

lemma fact_rep {a b p : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (a ^ 2 * b ^ 3).factorization p = 2 * a.factorization p + 3 * b.factorization p := by
  rw [Nat.factorization_mul (by positivity) (by positivity), Nat.factorization_pow,
    Nat.factorization_pow]
  simp

theorem rep_unique {a b a' b' : ℕ} (ha : 0 < a) (hb : 0 < b) (ha' : 0 < a') (hb' : 0 < b')
    (hsb : Squarefree b) (hsb' : Squarefree b') (h : a ^ 2 * b ^ 3 = a' ^ 2 * b' ^ 3) :
    a = a' ∧ b = b' := by
  have key : ∀ p, a.factorization p = a'.factorization p ∧ b.factorization p = b'.factorization p := by
    intro p
    have e := congrArg (fun n => n.factorization p) h
    simp only [fact_rep ha hb, fact_rep ha' hb'] at e
    have h1 := hsb.natFactorization_le_one p
    have h2 := hsb'.natFactorization_le_one p
    omega
  exact ⟨Nat.eq_of_factorization_eq ha.ne' ha'.ne' (fun p => (key p).1),
    Nat.eq_of_factorization_eq hb.ne' hb'.ne' (fun p => (key p).2)⟩

/-- The square part `a` of a powerful `n = a²b³`. -/
noncomputable def ra (n : ℕ) : ℕ :=
  if h : Powerful n then (exists_rep h).choose else 1

/-- The squarefree part `b` of a powerful `n = a²b³`. -/
noncomputable def rb (n : ℕ) : ℕ :=
  if h : Powerful n then (exists_rep h).choose_spec.choose else 1

lemma rep_spec {n : ℕ} (h : Powerful n) :
    0 < ra n ∧ 0 < rb n ∧ Squarefree (rb n) ∧ n = ra n ^ 2 * rb n ^ 3 := by
  unfold ra rb; rw [dif_pos h, dif_pos h]
  exact (exists_rep h).choose_spec.choose_spec

lemma ra_pos (n : ℕ) : 0 < ra n := by
  by_cases h : Powerful n
  · exact (rep_spec h).1
  · unfold ra; rw [dif_neg h]; exact one_pos

lemma rb_pos (n : ℕ) : 0 < rb n := by
  by_cases h : Powerful n
  · exact (rep_spec h).2.1
  · unfold rb; rw [dif_neg h]; exact one_pos

lemma rb_sqf {n : ℕ} (h : Powerful n) : Squarefree (rb n) := (rep_spec h).2.2.1

lemma rep_eq' {n : ℕ} (h : Powerful n) : n = ra n ^ 2 * rb n ^ 3 := (rep_spec h).2.2.2

lemma rep_eq {n a b : ℕ} (h : Powerful n) (ha : 0 < a) (hb : 0 < b) (hsb : Squarefree b)
    (hn : n = a ^ 2 * b ^ 3) : ra n = a ∧ rb n = b := by
  obtain ⟨h1, h2, h3, h4⟩ := rep_spec h
  exact rep_unique h1 h2 ha hb h3 hsb (h4.symm.trans hn)

/-- `k² ∣ n` with `n / k²` powerful iff `k ∣ a`. -/
theorem sq_dvd_powerful_iff {n k : ℕ} (h : Powerful n) (hk : 0 < k) :
    (k ^ 2 ∣ n ∧ Powerful (n / k ^ 2)) ↔ k ∣ ra n := by
  obtain ⟨h1, h2, h3, h4⟩ := rep_spec h
  constructor
  · rintro ⟨⟨q, hq⟩, hp⟩
    have hq' : n / k ^ 2 = q := by
      rw [hq]; exact Nat.mul_div_cancel_left q (by positivity)
    rw [hq'] at hp
    obtain ⟨e1, e2, e3, e4⟩ := rep_spec hp
    have : n = (k * ra q) ^ 2 * rb q ^ 3 := by
      rw [hq]; conv_lhs => rw [e4]
      ring
    have := (rep_eq h (Nat.mul_pos hk e1) e2 e3 this).1
    exact ⟨ra q, this⟩
  · rintro ⟨c, hc⟩
    have hc0 : 0 < c := Nat.pos_of_mul_pos_left (hc ▸ h1)
    have hn : n = k ^ 2 * (c ^ 2 * rb n ^ 3) := by
      conv_lhs => rw [h4, hc]
      ring
    refine ⟨⟨_, hn⟩, ?_⟩
    rw [hn, Nat.mul_div_cancel_left _ (by positivity)]
    exact powerful_sq_mul_cube hc0 h2

/-- Dividing a powerful `n` by `k²` with `k ∣ a` keeps `b` and divides `a` by `k`. -/
lemma rep_div {n k : ℕ} (h : Powerful n) (hk : 0 < k) (hkd : k ∣ ra n) :
    Powerful (n / k ^ 2) ∧ ra (n / k ^ 2) = ra n / k ∧ rb (n / k ^ 2) = rb n := by
  have hp := ((sq_dvd_powerful_iff h hk).2 hkd).2
  obtain ⟨c, hc⟩ := hkd
  obtain ⟨h1, h2, h3, h4⟩ := rep_spec h
  have hc0 : 0 < c := Nat.pos_of_mul_pos_left (hc ▸ h1)
  have hn : n / k ^ 2 = c ^ 2 * rb n ^ 3 := by
    conv_lhs => rw [h4, hc, show (k * c) ^ 2 * rb n ^ 3 = k ^ 2 * (c ^ 2 * rb n ^ 3) by ring]
    exact Nat.mul_div_cancel_left _ (by positivity)
  have := rep_eq hp hc0 h2 h3 hn
  refine ⟨hp, ?_, this.2⟩
  rw [this.1, hc, Nat.mul_div_cancel_left _ hk]

end Erdos938
