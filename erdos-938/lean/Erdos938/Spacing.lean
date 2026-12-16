import Erdos938.Consec

/-!
# The spacing lemma

Two consecutive progressions in the same dyadic block `M ≤ m < 2M` (`M ≥ 36`), with the same
squarefree parts `b₀, b₁, b₂`, the same content `gcd(a₀,a₁,a₂)` and the same *bucket*
`⌊2 d ⌊√M⌋ / m⌋` coincide.

The proof uses the integer `L = 2P₁ - P₀ - P₂`, `Pᵢ = aᵢ aᵢ' bᵢ³ = √(nᵢ nᵢ')`. It is even,
nonnegative, and `L² < 4`, so `L = 0`, which forces the progressions to be proportional.
(The paper bounds `L` via angles; here the bound is the exact identity
`L (2P₁ + P₀ + P₂)(α + β) = 2E²` with `α = mm' - dd'`, `β = P₀P₂`, `E = md' - m'd`.)
-/

namespace Erdos938

open Finset Classical

/-- Proportional triples with equal gcd are equal. -/
theorem eq_of_cross {a0 a1 a2 c0 c1 c2 : ℕ} (ha0 : 0 < a0) (hc0 : 0 < c0)
    (h1 : a1 * c0 = c1 * a0) (h2 : a2 * c0 = c2 * a0)
    (hg : Nat.gcd (Nat.gcd a0 a1) a2 = Nat.gcd (Nat.gcd c0 c1) c2) :
    a0 = c0 ∧ a1 = c1 ∧ a2 = c2 := by
  obtain ⟨u, u', hcop, hu, hu'⟩ := Nat.exists_coprime a0 c0
  set g := Nat.gcd a0 c0
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ ha0
  have hu0 : 0 < u := by rcases Nat.eq_zero_or_pos u with h | h <;> [simp [h] at hu; exact h]; omega
  have hu0' : 0 < u' := by
    rcases Nat.eq_zero_or_pos u' with h | h <;> [simp [h] at hu'; exact h]; omega
  -- a_l u' = c_l u
  have key : ∀ al cl : ℕ, al * c0 = cl * a0 → ∃ α, al = u * α ∧ cl = u' * α := by
    intro al cl h
    have h' : al * u' = cl * u := by
      rw [hu, hu'] at h
      have : (al * u') * g = (cl * u) * g := by linarith [h]
      exact Nat.eq_of_mul_eq_mul_right hg0 this
    have : u ∣ al * u' := ⟨cl, by rw [h']; ring⟩
    obtain ⟨α, hα⟩ := hcop.dvd_of_dvd_mul_right this
    refine ⟨α, hα, ?_⟩
    rw [hα] at h'
    have : cl * u = (u' * α) * u := by rw [← h']; ring
    exact Nat.eq_of_mul_eq_mul_right hu0 this
  obtain ⟨α1, e1, f1⟩ := key a1 c1 h1
  obtain ⟨α2, e2, f2⟩ := key a2 c2 h2
  obtain ⟨α0, e0, f0⟩ := key a0 c0 (by ring)
  rw [e0, e1, e2, f0, f1, f2, Nat.gcd_mul_left, Nat.gcd_mul_left, Nat.gcd_mul_left,
    Nat.gcd_mul_left] at hg
  have hα : 0 < Nat.gcd (Nat.gcd α0 α1) α2 := by
    refine Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ ?_)
    rcases Nat.eq_zero_or_pos α0 with h | h
    · rw [h] at e0; omega
    · exact h
  have : u = u' := Nat.eq_of_mul_eq_mul_right hα hg
  subst this
  exact ⟨by rw [e0, f0], by rw [e1, f1], by rw [e2, f2]⟩

/-- The bucket of a progression in the block `[M, 2M)`. -/
noncomputable def bucket (M x d : ℕ) : ℕ := (2 * d * Nat.sqrt M) / (x + d)

/-- Integer core of the spacing lemma. -/
theorem L_zero {m d m' d' P0 P1 P2 r M : ℤ} (hr : 1 ≤ r) (hM : M < (r + 1) ^ 2)
    (hm : M ≤ m) (hm2 : m < 2 * M) (hm' : M ≤ m') (hm2' : m' < 2 * M)
    (hd : 0 ≤ d) (hd' : 0 ≤ d') (h2d : 2 * d ≤ m) (h2d' : 2 * d' ≤ m')
    (hP0 : 0 ≤ P0) (hP1 : 0 ≤ P1) (hP2 : 0 ≤ P2)
    (e0 : P0 ^ 2 = (m - d) * (m' - d')) (e1 : P1 ^ 2 = m * m') (e2 : P2 ^ 2 = (m + d) * (m' + d'))
    (hb1 : -(m * m') < 2 * r * (d * m' - d' * m)) (hb2 : 2 * r * (d * m' - d' * m) < m * m') :
    m * d' = m' * d := by
  have hM0 : 0 < M := by nlinarith
  have hm0 : 0 < m := by linarith
  have hm0' : 0 < m' := by linarith
  have hmm : 0 < m * m' := mul_pos hm0 hm0'
  obtain ⟨α, hα⟩ : ∃ α, α = m * m' - d * d' := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = P0 * P2 := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = m * d' - m' * d := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = P0 + P2 := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = 2 * P1 - S := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = m * m' := ⟨_, rfl⟩
  have hβ0 : 0 ≤ β := hβ ▸ mul_nonneg hP0 hP2
  have hβsq : β ^ 2 = (m ^ 2 - d ^ 2) * (m' ^ 2 - d' ^ 2) := by
    rw [hβ, mul_pow, e0, e2]; ring
  have hdd : 4 * (d * d') ≤ Q := by
    rw [hQ]; have := mul_le_mul h2d h2d' (by linarith) (by linarith); linarith
  have hα0 : 3 * Q ≤ 4 * α := by rw [hα]; rw [hQ] at hdd ⊢; linarith
  have hβ1 : 3 * Q ≤ 4 * β := by
    have h1 : 3 * m ^ 2 ≤ 4 * (m ^ 2 - d ^ 2) := by nlinarith
    have h2 : 3 * m' ^ 2 ≤ 4 * (m' ^ 2 - d' ^ 2) := by nlinarith
    have h3 : (3 * Q) ^ 2 ≤ (4 * β) ^ 2 := by
      have e : (3 * Q) ^ 2 = (3 * m ^ 2) * (3 * m' ^ 2) := by rw [hQ]; ring
      have e' : (4 * β) ^ 2 = (4 * (m ^ 2 - d ^ 2)) * (4 * (m' ^ 2 - d' ^ 2)) := by
        rw [mul_pow, hβsq]; ring
      rw [e, e']
      exact mul_le_mul h1 h2 (by positivity) (by nlinarith)
    exact (pow_le_pow_iff_left₀ (by rw [hQ]; positivity) (by linarith) two_ne_zero).1 h3
  have hαβ : (α - β) * (α + β) = E ^ 2 := by
    have : (α - β) * (α + β) = α ^ 2 - β ^ 2 := by ring
    rw [this, hβsq, hα, hE]; ring
  have hLid : L * (2 * P1 + S) = 2 * (α - β) := by
    have : L * (2 * P1 + S) = 4 * P1 ^ 2 - (P0 ^ 2 + P2 ^ 2 + 2 * β) := by
      rw [hL, hS, hβ]; ring
    rw [this, e0, e1, e2, hα]; ring
  have hS0 : 0 ≤ S := hS ▸ add_nonneg hP0 hP2
  have hab : 3 * Q ≤ 2 * (α + β) := by linarith
  have hαβ0 : 0 ≤ α - β := by
    by_contra hc; push Not at hc
    have : (α - β) * (α + β) < 0 := mul_neg_of_neg_of_pos hc (by linarith)
    nlinarith [sq_nonneg E]
  have hL0 : 0 ≤ L := by
    by_contra hneg; push Not at hneg
    have h2 : 0 < 2 * P1 + S := by
      rcases (lt_or_eq_of_le (add_nonneg (mul_nonneg (by norm_num : (0:ℤ) ≤ 2) hP1) hS0)) with h | h
      · exact h
      · have : 2 * P1 = 0 := by linarith
        have : P1 = 0 := by linarith
        rw [this] at e1; nlinarith
    have : L * (2 * P1 + S) < 0 := mul_neg_of_neg_of_pos hneg h2
    linarith
  -- parity
  have hpar : Even L := by
    have h1 : Even (P0 ^ 2 + P2 ^ 2) := by
      rw [e0, e2]; exact ⟨m * m' + d * d', by ring⟩
    have h2 : Even (S ^ 2) := by
      have : S ^ 2 = (P0 ^ 2 + P2 ^ 2) + 2 * β := by rw [hS, hβ]; ring
      rw [this]; exact h1.add (even_two_mul _)
    have h3 : Even S := (Int.even_pow' (by norm_num)).1 h2
    rw [hL]; exact (even_two_mul _).sub h3
  -- the bound L² < 4
  have hr2 : M < 4 * r ^ 2 := by nlinarith
  have hE2 : 4 * r ^ 2 * E ^ 2 < Q ^ 2 := by
    have h1 : (2 * r * (d * m' - d' * m)) ^ 2 < (m * m') ^ 2 := sq_lt_sq' hb1 hb2
    have : (2 * r * (d * m' - d' * m)) ^ 2 = 4 * r ^ 2 * E ^ 2 := by rw [hE]; ring
    rw [hQ]; linarith
  have hkey : L * (2 * P1 + S) * (2 * (α + β)) = 4 * E ^ 2 := by
    rw [hLid]; linear_combination 4 * hαβ
  have hA : L * (2 * P1) * (3 * Q) ≤ L * (2 * P1 + S) * (2 * (α + β)) := by
    apply mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hL0) hab (by linarith)
    exact mul_nonneg hL0 (by linarith)
  have hB : L * (2 * P1) * (3 * Q) ≤ 4 * E ^ 2 := by linarith
  have hC : (L * (2 * P1) * (3 * Q)) ^ 2 ≤ (4 * E ^ 2) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (mul_nonneg hL0 (by linarith)) (by linarith)) hB 2
  have h9 : 36 * L ^ 2 * Q ^ 3 ≤ 16 * (E ^ 2) ^ 2 := by
    have : (L * (2 * P1) * (3 * Q)) ^ 2 = 36 * L ^ 2 * Q ^ 3 := by
      have : (L * (2 * P1) * (3 * Q)) ^ 2 = 36 * L ^ 2 * P1 ^ 2 * Q ^ 2 := by ring
      rw [this, e1, ← hQ]; ring
    rw [← this]; linarith
  have h16 : 16 * r ^ 4 * (E ^ 2) ^ 2 < (Q ^ 2) ^ 2 := by
    have := pow_lt_pow_left₀ hE2 (by positivity) (two_ne_zero)
    have e : (4 * r ^ 2 * E ^ 2) ^ 2 = 16 * r ^ 4 * (E ^ 2) ^ 2 := by ring
    linarith
  have hQ0 : 0 < Q := hQ ▸ hmm
  have hfin : 36 * L ^ 2 * r ^ 4 < Q := by
    have hr4 : 0 < r ^ 4 := by positivity
    have s1 : 36 * L ^ 2 * Q ^ 3 * r ^ 4 ≤ 16 * (E ^ 2) ^ 2 * r ^ 4 :=
      mul_le_mul_of_nonneg_right h9 hr4.le
    have s2 : 36 * L ^ 2 * r ^ 4 * Q ^ 3 < Q * Q ^ 3 := by
      have : (Q ^ 2) ^ 2 = Q * Q ^ 3 := by ring
      nlinarith
    exact lt_of_mul_lt_mul_right s2 (by positivity)
  have hQ4 : Q < 4 * M ^ 2 := by
    rw [hQ]; have := mul_lt_mul'' hm2 hm2' hm0.le hm0'.le; linarith
  have hL2 : L ^ 2 < 4 := by
    have h2 : M ^ 2 < 16 * r ^ 4 := by
      have := pow_lt_pow_left₀ hr2 hM0.le two_ne_zero
      have e : (4 * r ^ 2) ^ 2 = 16 * r ^ 4 := by ring
      linarith
    have h3 : 0 < r ^ 4 := by positivity
    have : 36 * L ^ 2 * r ^ 4 < 64 * r ^ 4 := by linarith
    have : 36 * L ^ 2 < 64 := lt_of_mul_lt_mul_right (by linarith) h3.le
    linarith
  have hLz : L = 0 := by
    have : L < 2 := by
      by_contra hc; push Not at hc
      have h1 := mul_le_mul hc hc (by norm_num) hL0
      have h4 : L * L < 4 := by rw [← sq]; exact hL2
      linarith
    obtain ⟨t, ht⟩ := hpar
    omega
  have hab' : α = β := by
    rw [hLz] at hLid; linarith
  have : E ^ 2 = 0 := by rw [← hαβ, hab']; ring
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  rw [hE] at this; linarith

lemma psq {n n' a c b : ℕ} (hn : n = a ^ 2 * b ^ 3) (hn' : n' = c ^ 2 * b ^ 3) :
    ((a * c * b ^ 3 : ℕ) : ℤ) ^ 2 = (n : ℤ) * n' := by
  subst hn hn'; push_cast; ring

lemma cross_of_prop {n n' al cl bl N N' a0 c0 b0 : ℕ} (hbl : 0 < bl) (hb0 : 0 < b0)
    (hn : n = al ^ 2 * bl ^ 3) (hn' : n' = cl ^ 2 * bl ^ 3) (hN : N = a0 ^ 2 * b0 ^ 3)
    (hN' : N' = c0 ^ 2 * b0 ^ 3) (he : n * N' = n' * N) : al * c0 = cl * a0 := by
  subst hn hn' hN hN'
  have : (al * c0) ^ 2 * (bl ^ 3 * b0 ^ 3) = (cl * a0) ^ 2 * (bl ^ 3 * b0 ^ 3) := by
    linear_combination he
  have := Nat.eq_of_mul_eq_mul_right (by positivity) this
  exact (Nat.pow_left_injective two_ne_zero) this

/-- **Spacing lemma.** -/
theorem spacing {M x d x' d' : ℕ} (hM : 36 ≤ M) (h : ConsecAP x d) (h' : ConsecAP x' d')
    (hm : M ≤ x + d) (hm2 : x + d < 2 * M) (hm' : M ≤ x' + d') (hm2' : x' + d' < 2 * M)
    (hb0 : rb x = rb x') (hb1 : rb (x + d) = rb (x' + d')) (hb2 : rb (x + 2 * d) = rb (x' + 2 * d'))
    (hk : content x d = content x' d') (hj : bucket M x d = bucket M x' d') :
    x = x' ∧ d = d' := by
  set r := Nat.sqrt M with hrdef
  have hr1 : 1 ≤ r := Nat.sqrt_pos.2 (by omega)
  have hrM : M < (r + 1) * (r + 1) := Nat.lt_succ_sqrt M
  have h2d := h.two_d_le (by omega)
  have h2d' := h'.two_d_le (by omega)
  obtain ⟨A0, B0, -, e0⟩ := rep_spec h.p0
  obtain ⟨A1, B1, -, e1⟩ := rep_spec h.p1
  obtain ⟨A2, B2, -, e2⟩ := rep_spec h.p2
  obtain ⟨A0', B0', -, e0'⟩ := rep_spec h'.p0
  obtain ⟨A1', B1', -, e1'⟩ := rep_spec h'.p1
  obtain ⟨A2', B2', -, e2'⟩ := rep_spec h'.p2
  rw [← hb0] at e0'; rw [← hb1] at e1'; rw [← hb2] at e2'
  -- P_i
  have q0 : (((ra x) * (ra x') * (rb x) ^ 3 : ℕ) : ℤ) ^ 2 = ((x + d : ℕ) - d) * ((x' + d' : ℕ) - d') := by
    rw [psq e0 e0']; push_cast; ring
  have q1 : (((ra (x + d)) * (ra (x' + d')) * (rb (x + d)) ^ 3 : ℕ) : ℤ) ^ 2 = ((x + d : ℕ) : ℤ) * ((x' + d' : ℕ) : ℤ) := by
    rw [psq e1 e1']
  have q2 : (((ra (x + 2 * d)) * (ra (x' + 2 * d')) * (rb (x + 2 * d)) ^ 3 : ℕ) : ℤ) ^ 2 = ((x + d : ℕ) + d) * ((x' + d' : ℕ) + d') := by
    rw [psq e2 e2']; push_cast; ring
  -- bucket inequality
  have hbk : -(((x + d : ℕ) : ℤ) * ((x' + d' : ℕ) : ℤ)) <
        2 * (r : ℤ) * ((d : ℤ) * ((x' + d' : ℕ) : ℤ) - (d' : ℤ) * ((x + d : ℕ) : ℤ)) ∧
      2 * (r : ℤ) * ((d : ℤ) * ((x' + d' : ℕ) : ℤ) - (d' : ℤ) * ((x + d : ℕ) : ℤ)) <
        ((x + d : ℕ) : ℤ) * ((x' + d' : ℕ) : ℤ) := by
    unfold bucket at hj
    rw [← hrdef] at hj
    set j := 2 * d * r / (x + d)
    have hmpos : 0 < x + d := by omega
    have hmpos' : 0 < x' + d' := by omega
    have f1 := Nat.div_add_mod (2 * d * r) (x + d)
    have f2 := Nat.mod_lt (2 * d * r) hmpos
    have f1' := Nat.div_add_mod (2 * d' * r) (x' + d')
    have f2' := Nat.mod_lt (2 * d' * r) hmpos'
    rw [← hj] at f1'
    set e := 2 * d * r % (x + d)
    set e' := 2 * d' * r % (x' + d')
    have g1 : ((2 * d * r : ℕ) : ℤ) = (x + d : ℕ) * j + e := by exact_mod_cast f1.symm
    have g2 : ((2 * d' * r : ℕ) : ℤ) = (x' + d' : ℕ) * j + e' := by exact_mod_cast f1'.symm
    have id : 2 * (r : ℤ) * ((d : ℤ) * ((x' + d' : ℕ) : ℤ) - (d' : ℤ) * ((x + d : ℕ) : ℤ)) =
        (e : ℤ) * ((x' + d' : ℕ) : ℤ) - (e' : ℤ) * ((x + d : ℕ) : ℤ) := by
      push_cast at g1 g2 ⊢
      linear_combination ((x' : ℤ) + d') * g1 - ((x : ℤ) + d) * g2
    rw [id]
    have f2z : (e : ℤ) < ((x + d : ℕ) : ℤ) := by exact_mod_cast f2
    have f2z' : (e' : ℤ) < ((x' + d' : ℕ) : ℤ) := by exact_mod_cast f2'
    have : (0 : ℤ) ≤ e := by positivity
    have : (0 : ℤ) ≤ e' := by positivity
    have p1 : (0 : ℤ) < ((x + d : ℕ) : ℤ) := by exact_mod_cast hmpos
    have p2 : (0 : ℤ) < ((x' + d' : ℕ) : ℤ) := by exact_mod_cast hmpos'
    have k1 := mul_lt_mul_of_pos_right f2z p2
    have k2 := mul_lt_mul_of_pos_right f2z' p1
    have k3 := mul_nonneg this (le_of_lt p1)
    have k4 := mul_nonneg ‹(0:ℤ) ≤ e› (le_of_lt p2)
    constructor <;> linarith
  have hcore := L_zero (m := ((x + d : ℕ) : ℤ)) (d := d) (m' := ((x' + d' : ℕ) : ℤ)) (d' := d')
    (P0 := ((ra x * ra x' * rb x ^ 3 : ℕ) : ℤ))
    (P1 := ((ra (x + d) * ra (x' + d') * rb (x + d) ^ 3 : ℕ) : ℤ))
    (P2 := ((ra (x + 2 * d) * ra (x' + 2 * d') * rb (x + 2 * d) ^ 3 : ℕ) : ℤ))
    (r := r) (M := M) (by exact_mod_cast hr1) (by push_cast; nlinarith [hrM])
    (by exact_mod_cast hm) (by push_cast; push_cast at hm2; linarith)
    (by exact_mod_cast hm') (by push_cast; push_cast at hm2'; linarith)
    (by positivity) (by positivity) (by push_cast; push_cast at h2d; linarith)
    (by push_cast; push_cast at h2d'; linarith) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _)
    q0 q1 q2 hbk.1 hbk.2
  -- proportional: x d' = x' d
  have hprop : x * d' = x' * d := by
    push_cast at hcore
    have : ((x * d' : ℕ) : ℤ) = ((x' * d : ℕ) : ℤ) := by push_cast; linarith
    exact_mod_cast this
  -- a_l c_0 = c_l a_0
  have hb0p : 0 < (rb x) := rb_pos _
  have hb1p : 0 < (rb (x + d)) := rb_pos _
  have hb2p : 0 < (rb (x + 2 * d)) := rb_pos _
  have c1e := cross_of_prop hb1p hb0p e1 e1' e0 e0' (by
    calc (x + d) * x' = x * x' + x' * d := by ring
      _ = x * x' + x * d' := by rw [hprop]
      _ = (x' + d') * x := by ring)
  have c2e := cross_of_prop hb2p hb0p e2 e2' e0 e0' (by
    calc (x + 2 * d) * x' = x * x' + 2 * (x' * d) := by ring
      _ = x * x' + 2 * (x * d') := by rw [hprop]
      _ = (x' + 2 * d') * x := by ring)
  have hgcd : Nat.gcd (Nat.gcd (ra x) (ra (x + d))) (ra (x + 2 * d)) = Nat.gcd (Nat.gcd (ra x') (ra (x' + d'))) (ra (x' + 2 * d')) := hk
  obtain ⟨r0, r1, -⟩ := eq_of_cross (ra_pos _) (ra_pos _) c1e c2e hgcd
  have hx : x = x' := by
    calc x = ra x ^ 2 * rb x ^ 3 := e0
      _ = ra x' ^ 2 * rb x ^ 3 := by rw [r0]
      _ = x' := e0'.symm
  have hm : x + d = x' + d' := by
    calc x + d = ra (x + d) ^ 2 * rb (x + d) ^ 3 := e1
      _ = ra (x' + d') ^ 2 * rb (x + d) ^ 3 := by rw [r1]
      _ = x' + d' := e1'.symm
  omega

end Erdos938
