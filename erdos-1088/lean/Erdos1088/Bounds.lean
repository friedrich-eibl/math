import Erdos1088.Geom

/-!
# The final estimate: `2^{O_n(√d)}`
-/

open Finset

namespace Erdos1088

lemma succ_le_two_pow (s : ℕ) : s + 1 ≤ 2 ^ s := Nat.lt_two_pow_self

lemma sqrt_add_three (d : ℕ) : Nat.sqrt (d + 3) + 1 ≤ 3 * (Nat.sqrt d + 1) := by
  have h : Nat.sqrt (d + 3) < Nat.sqrt d + 2 := by
    rw [Nat.sqrt_lt']
    have := Nat.lt_succ_sqrt' d
    rw [Nat.succ_eq_add_one] at this
    have e1 : (Nat.sqrt d + 1) ^ 2 = Nat.sqrt d ^ 2 + 2 * Nat.sqrt d + 1 := by ring
    have e2 : (Nat.sqrt d + 2) ^ 2 = Nat.sqrt d ^ 2 + 4 * Nat.sqrt d + 4 := by ring
    omega
  omega

lemma d3_le (d : ℕ) : d + 3 ≤ 2 ^ (2 * (Nat.sqrt d + 1)) := by
  have h1 := Nat.lt_succ_sqrt' d
  rw [Nat.succ_eq_add_one] at h1
  have h2 : Nat.sqrt d + 2 ≤ 2 ^ (Nat.sqrt d + 1) := succ_le_two_pow _
  calc d + 3 ≤ (Nat.sqrt d + 2) ^ 2 := by nlinarith
    _ ≤ (2 ^ (Nat.sqrt d + 1)) ^ 2 := Nat.pow_le_pow_left h2 2
    _ = 2 ^ (2 * (Nat.sqrt d + 1)) := by rw [← pow_mul, mul_comm]

/-- the constant in the cost of one round -/
def cR (K : ℕ) : ℕ := 2 ^ 142 * (2 * K + 3) ^ 2 + 19 * K + 6

lemma costR_le (K d : ℕ) : costR K (d + 2) ≤ 2 ^ (cR K * (Nat.sqrt (d + 3) + 1)) := by
  set s := Nat.sqrt (d + 3) + 1 with hs
  have hs1 : 1 ≤ s := by omega
  have hKb : Kb (d + 3) ≤ 2 ^ (s + 7) := by
    unfold Kb
    have := succ_le_two_pow s
    rw [pow_add]
    have : (2:ℕ) ^ 7 = 128 := by norm_num
    nlinarith
  have hNL : NL (d + 3) (2 * K + 2) = 2 ^ 142 * s * (2 * K + 3) ^ 2 := by
    unfold NL; rw [← hs]
  unfold costR
  rw [show d + 2 + 1 = d + 3 by ring, hNL]
  have hK2 : K + 2 ≤ 2 ^ (K + 2) := (succ_le_two_pow _).trans' (by omega)
  calc 2 ^ K * 2 ^ K * 4 * (Kb (d + 3) ^ 2) ^ K * 2 * 2 ^ (2 ^ 142 * s * (2 * K + 3) ^ 2 + 1) *
        (K + 2)
      ≤ 2 ^ K * 2 ^ K * 2 ^ 2 * ((2 ^ (s + 7)) ^ 2) ^ K * 2 ^ 1 *
        2 ^ (2 ^ 142 * s * (2 * K + 3) ^ 2 + 1) * 2 ^ (K + 2) := by
          gcongr <;> norm_num
    _ = 2 ^ (K + K + 2 + 2 * K * (s + 7) + 1 + (2 ^ 142 * s * (2 * K + 3) ^ 2 + 1) + (K + 2)) := by
          rw [← pow_mul, ← pow_mul]; simp only [← pow_add]; ring_nf
    _ ≤ 2 ^ (cR K * s) := by
          apply Nat.pow_le_pow_right (by norm_num)
          unfold cR
          nlinarith

lemma cost3_le (K d : ℕ) : cost3 K (d + 2) ≤ 2 ^ (3 * K * cR K * (Nat.sqrt d + 1)) := by
  unfold cost3
  calc costR K (d + 2) ^ K ≤ (2 ^ (cR K * (Nat.sqrt (d + 3) + 1))) ^ K :=
        Nat.pow_le_pow_left (costR_le K d) K
    _ = 2 ^ (K * (cR K * (Nat.sqrt (d + 3) + 1))) := by rw [← pow_mul, mul_comm]
    _ ≤ 2 ^ (3 * K * cR K * (Nat.sqrt d + 1)) := by
        apply Nat.pow_le_pow_right (by norm_num)
        have := sqrt_add_three d
        have := Nat.mul_le_mul_left (K * cR K) this
        nlinarith

lemma Gc_pos (R n : ℕ) (hn : 1 ≤ n) : ∀ i, 1 ≤ Gc R n i
  | 0 => le_rfl
  | i + 1 => by
    simp only [Gc]
    have : 1 ≤ Mj R n (Gc R n i) := by
      unfold Mj; have := N0_pos R n (Gc R n i); have : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ hn
      nlinarith
    have h2 := Nat.one_le_pow n _ this
    calc 1 = 1 * 1 := rfl
      _ ≤ n * Mj R n (Gc R n i) ^ n := Nat.mul_le_mul hn h2

lemma Gc_le (R n : ℕ) (hn : 1 ≤ n) (i : ℕ) :
    Gc R n i ≤ (96 * n ^ 4 * Pk R n) ^ ((n + 1) ^ (i + 1)) := by
  set Y := 96 * n ^ 4 * Pk R n with hY
  have hY1 : 1 ≤ Y := by
    have := Pk_pos R n; have : 1 ≤ n ^ 4 := Nat.one_le_pow _ _ hn; rw [hY]; nlinarith
  have hnY : n ≤ Y := by
    have := Pk_pos R n
    have : n ≤ n ^ 4 := by
      calc n = n ^ 1 := (pow_one n).symm
        _ ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
    rw [hY]; nlinarith
  induction i with
  | zero => simp only [Gc]; exact Nat.one_le_pow _ _ hY1
  | succ i ih =>
    simp only [Gc]
    set G := Gc R n i
    have hG := Gc_pos R n hn i
    have hM : Mj R n G ≤ Y * G := by
      unfold Mj N0
      rw [hY]
      have h1 : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ hn
      have h2 : G + n ^ 2 + 1 ≤ 3 * n ^ 2 * G := by nlinarith
      have h3 := Nat.mul_le_mul_left (32 * n ^ 2 * Pk R n) h2
      have e1 : 4 * n ^ 2 * (8 * Pk R n * (G + n ^ 2 + 1)) =
          32 * n ^ 2 * Pk R n * (G + n ^ 2 + 1) := by ring
      have e2 : 96 * n ^ 4 * Pk R n * G = 32 * n ^ 2 * Pk R n * (3 * n ^ 2 * G) := by ring
      rw [e1, e2]; exact h3
    have hexp : 1 + n + n * (n + 1) ^ (i + 1) ≤ (n + 1) ^ (i + 1 + 1) := by
      have : n + 1 ≤ (n + 1) ^ (i + 1) := by
        calc n + 1 = (n + 1) ^ 1 := (pow_one _).symm
          _ ≤ (n + 1) ^ (i + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have e : (n + 1) ^ (i + 1 + 1) = n * (n + 1) ^ (i + 1) + (n + 1) ^ (i + 1) := by ring
      rw [e]; linarith
    calc n * Mj R n G ^ n ≤ Y * (Y * G) ^ n := Nat.mul_le_mul hnY (Nat.pow_le_pow_left hM n)
      _ ≤ Y * (Y * Y ^ ((n + 1) ^ (i + 1))) ^ n :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ ih) n)
      _ = Y ^ (1 + n + n * (n + 1) ^ (i + 1)) := by
          rw [← pow_succ', ← pow_mul, ← pow_succ']; ring_nf
      _ ≤ Y ^ ((n + 1) ^ (i + 1 + 1)) := Nat.pow_le_pow_right hY1 hexp

/-- the constant of the final estimate -/
def c6 (n : ℕ) : ℕ := (7 + 4 * n + 2 * Kn n) * (n + 1) ^ n + 3 * Kn n * cR (Kn n)

lemma fac_le (n d : ℕ) (hn : 1 ≤ n) :
    Gc (d + 2) n (n - 1) * cost3 (Kn n) (d + 2) ≤ 2 ^ (c6 n * (Nat.sqrt d + 1)) := by
  set a := Nat.sqrt d + 1 with ha
  have ha1 : 1 ≤ a := by omega
  have hY : 96 * n ^ 4 * Pk (d + 2) n ≤ 2 ^ ((7 + 4 * n + 2 * Kn n) * a) := by
    unfold Pk
    rw [show d + 2 + 1 = d + 3 by ring]
    have h1 : (96 : ℕ) ≤ 2 ^ 7 := by norm_num
    have h2 : n ^ 4 ≤ 2 ^ (4 * n) := by
      rw [mul_comm 4 n, pow_mul]
      exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le 4
    have h3 : (d + 3) ^ Kn n ≤ 2 ^ (2 * a * Kn n) := by
      rw [pow_mul]; exact Nat.pow_le_pow_left (d3_le d) _
    calc 96 * n ^ 4 * (d + 3) ^ Kn n ≤ 2 ^ 7 * 2 ^ (4 * n) * 2 ^ (2 * a * Kn n) := by gcongr
      _ = 2 ^ (7 + 4 * n + 2 * a * Kn n) := by rw [← pow_add, ← pow_add]
      _ ≤ 2 ^ ((7 + 4 * n + 2 * Kn n) * a) := by
          apply Nat.pow_le_pow_right (by norm_num); nlinarith
  have hG : Gc (d + 2) n (n - 1) ≤ 2 ^ ((7 + 4 * n + 2 * Kn n) * (n + 1) ^ n * a) := by
    refine (Gc_le (d + 2) n hn (n - 1)).trans ?_
    rw [Nat.sub_add_cancel hn]
    calc (96 * n ^ 4 * Pk (d + 2) n) ^ (n + 1) ^ n ≤
        (2 ^ ((7 + 4 * n + 2 * Kn n) * a)) ^ (n + 1) ^ n := Nat.pow_le_pow_left hY _
      _ = 2 ^ ((7 + 4 * n + 2 * Kn n) * (n + 1) ^ n * a) := by rw [← pow_mul]; ring_nf
  have hC := cost3_le (Kn n) d
  calc Gc (d + 2) n (n - 1) * cost3 (Kn n) (d + 2) ≤
      2 ^ ((7 + 4 * n + 2 * Kn n) * (n + 1) ^ n * a) * 2 ^ (3 * Kn n * cR (Kn n) * a) :=
        Nat.mul_le_mul hG hC
    _ = 2 ^ (c6 n * a) := by rw [← pow_add]; unfold c6; ring_nf

/-- **the bound in every dimension** -/
theorem good_all (n : ℕ) (hn : 1 ≤ n) :
    ∀ d, Good n d ⌊(2 : ℝ) ^ ((8 * c6 n : ℝ) * Real.sqrt d)⌋₊ := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simpa using good_zero n
    set Z : ℝ := 8 * c6 n
    have hZ : 0 ≤ Z := by positivity
    set h := ⌊(2 : ℝ) ^ (Z * Real.sqrt (d / 2 : ℕ))⌋₊
    have hstep := good_step n h d hn (ih (d / 2) (by omega))
    refine good_mono hstep ?_
    rw [Nat.le_floor_iff (by positivity)]
    set G := Gc (d + 2) n (n - 1)
    set C := cost3 (Kn n) (d + 2)
    have hC1 : 1 ≤ C := Nat.one_le_pow _ _ (costR_pos _ _)
    have hfac := fac_le n d hn
    have hh : (h : ℝ) ≤ 2 ^ (Z * Real.sqrt (d / 2 : ℕ)) := Nat.floor_le (by positivity)
    have hone : (1 : ℝ) ≤ 2 ^ (Z * Real.sqrt (d / 2 : ℕ)) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    have hmax : ((max (C * h) 1 : ℕ) : ℝ) ≤ C * 2 ^ (Z * Real.sqrt (d / 2 : ℕ)) := by
      push_cast
      apply max_le
      · exact mul_le_mul_of_nonneg_left hh (by positivity)
      · have : (1 : ℝ) ≤ C := by exact_mod_cast hC1
        nlinarith
    have hGC : ((G * C : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((c6 n : ℝ) * ((Nat.sqrt d : ℝ) + 1)) := by
      have := (Nat.cast_le (α := ℝ)).2 hfac
      push_cast at this
      rw [← Real.rpow_natCast] at this
      push_cast at this ⊢
      exact this
    -- exponents
    have hsd : (1 : ℝ) ≤ Real.sqrt d := by
      rw [Real.one_le_sqrt]; exact_mod_cast hd
    have ha : (Nat.sqrt d : ℝ) + 1 ≤ 2 * Real.sqrt d := by
      have := Real.nat_sqrt_le_real_sqrt (a := d)
      linarith
    have hhalf : Real.sqrt (d / 2 : ℕ) ≤ 3 / 4 * Real.sqrt d := by
      rw [show (3 / 4 : ℝ) * Real.sqrt d = Real.sqrt (9 / 16 * d) by
        rw [Real.sqrt_mul (by norm_num), show (9 / 16 : ℝ) = (3 / 4) ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]]
      apply Real.sqrt_le_sqrt
      have : ((d / 2 : ℕ) : ℝ) ≤ (d : ℝ) / 2 := by
        rw [le_div_iff₀ (by norm_num)]; exact_mod_cast Nat.div_mul_le_self d 2
      have : (0 : ℝ) ≤ d := by positivity
      linarith
    have hexp : (c6 n : ℝ) * ((Nat.sqrt d : ℝ) + 1) + Z * Real.sqrt (d / 2 : ℕ) ≤
        Z * Real.sqrt d := by
      have hc : (0 : ℝ) ≤ c6 n := by positivity
      have e1 := mul_le_mul_of_nonneg_left ha hc
      have e2 := mul_le_mul_of_nonneg_left hhalf hZ
      simp only [Z] at e2 ⊢
      nlinarith
    calc ((G * max (C * h) 1 : ℕ) : ℝ) = (G : ℝ) * ((max (C * h) 1 : ℕ) : ℝ) := by push_cast; ring
      _ ≤ (G : ℝ) * (C * 2 ^ (Z * Real.sqrt (d / 2 : ℕ))) :=
          mul_le_mul_of_nonneg_left hmax (by positivity)
      _ = ((G * C : ℕ) : ℝ) * 2 ^ (Z * Real.sqrt (d / 2 : ℕ)) := by push_cast; ring
      _ ≤ (2 : ℝ) ^ ((c6 n : ℝ) * ((Nat.sqrt d : ℝ) + 1)) * 2 ^ (Z * Real.sqrt (d / 2 : ℕ)) :=
          mul_le_mul_of_nonneg_right hGC (by positivity)
      _ = (2 : ℝ) ^ ((c6 n : ℝ) * ((Nat.sqrt d : ℝ) + 1) + Z * Real.sqrt (d / 2 : ℕ)) := by
          rw [Real.rpow_add (by norm_num)]
      _ ≤ (2 : ℝ) ^ (Z * Real.sqrt d) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp

end Erdos1088
