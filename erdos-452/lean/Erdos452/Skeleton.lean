import Erdos452.Statement
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Fintype.Pi
import Mathlib.NumberTheory.Bertrand
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Proof skeleton for the lower bound (LowerBound452.tex)

This file holds the definitions only. All statements are proved in the other files;
the final theorem is `Erdos452.lowerBound_main` in `Main.lean`.

Section numbers refer to `LowerBound452.tex`.
-/

open Real Finset

namespace Erdos452

/-! ## §2 Parameters (all depend on `t`, where `2^(2^t) ≤ x < 2^(2^(t+1))`) -/

def s (t : ℕ) : ℕ := Nat.log 2 (t + 1)
def J (t : ℕ) : ℕ := 1 + s t / 2
def m (t : ℕ) : ℕ := 2 ^ t / (16 * (t + 1))
def M (t : ℕ) : ℕ := J t * m t
def hh (t : ℕ) : ℕ := M t / (8 * (t + 1))
def bexp (t j : ℕ) : ℕ := s t ^ 3 * 3 ^ j
def Y (t j : ℕ) : ℕ := 2 ^ (t + bexp t j)
/-- The primes in `(Y_j, 4 Y_j]`.
(Deviation from the paper, which uses `(Y_j, 2 Y_j]`: with factor 4 the prime supply follows
directly from Mathlib's Chebyshev bounds. Every estimate of the paper is unaffected.) -/
def Pset (t j : ℕ) : Finset ℕ := (Ioc (Y t j) (4 * Y t j)).filter Nat.Prime

/-! ### Prime supply (eq. (supply)): only a Chebyshev-type lower bound is needed. -/

/-! ## §2 The random model and the polynomial `∑ D_u Z^u` -/

/-- Admissible starting points `n` with `x ≤ n+1` and `n + h ≤ 2x`. -/
noncomputable def Nset (x : ℝ) (h : ℕ) : Finset ℕ :=
  (Finset.range (⌊2 * x⌋₊ + 1)).filter (fun n => x ≤ (n : ℝ) + 1 ∧ (n : ℝ) + h ≤ 2 * x)

/-- Choices of `T = (T_0, …, T_{J-1})`, each `T_j` an `m`-subset of `P_j`. -/
def Tset (t : ℕ) : Finset (Fin (J t) → Finset ℕ) :=
  Fintype.piFinset (fun j => (Pset t j).powersetCard (m t))

def Tunion (t : ℕ) (T : Fin (J t) → Finset ℕ) : Finset ℕ := Finset.univ.biUnion T

/-- Weighted divisor count `f_p(n) = p ∑_{i=1}^h w_i 1_{p | n+i}`. -/
def f (h : ℕ) (w : ℕ → ℤ) (p n : ℕ) : ℤ :=
  (p : ℤ) * ∑ i ∈ Icc 1 h, if p ∣ n + i then w i else 0

def bw (h : ℕ) (w : ℕ → ℤ) : ℤ := ∑ i ∈ Icc 1 h, w i

/-- `∑_u D_u Z^u = ∑_{n,T} ∏_{p ∈ T} (b + (f_p(n) - b) Z)`. -/
noncomputable def Dpoly (t : ℕ) (x : ℝ) (w : ℕ → ℤ) : Polynomial ℤ :=
  ∑ n ∈ Nset x (hh t), ∑ T ∈ Tset t, ∏ p ∈ Tunion t T,
    (Polynomial.C (bw (hh t) w) + Polynomial.C (f (hh t) w p n - bw (hh t) w) * Polynomial.X)

def unmarked : ℕ → ℤ := fun _ => 1
def marked (i₀ : ℕ) : ℕ → ℤ := fun i => if i = i₀ then 1 else 4

/-- The scale of `x` attached to `t`. -/
def OnScale (t : ℕ) (x : ℝ) : Prop := (2 : ℝ) ^ (2 ^ t) ≤ x ∧ x < (2 : ℝ) ^ (2 ^ (t + 1))

/-! ## §4 Reduction: Lemma 2 ⇒ a run of length `h` -/

/-- Number of selected primes dividing `n + i`. -/
def Ncount (t : ℕ) (T : Fin (J t) → Finset ℕ) (n i : ℕ) : ℕ :=
  ((Tunion t T).filter (fun p => p ∣ n + i)).card

end Erdos452
