import Erdos452.F1
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Algebra.BigOperators.Associated
/-! # Denominators of frequency sums `∑ δ_p / p` -/
open Real Finset
namespace Erdos452

lemma dZ_ge_of_den (θ : ℝ) (q : ℕ) (hq : 0 < q) (K : ℤ) (hK : (q : ℝ) * θ = K)
    (hnd : ¬ (q : ℤ) ∣ K) : 1 / (q : ℝ) ≤ dZ θ := by
  unfold dZ
  set k := round θ
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  have hne : K - q * k ≠ 0 := by
    intro h; apply hnd; exact ⟨k, by linarith⟩
  have h1 : (1:ℝ) ≤ |((K - q * k : ℤ) : ℝ)| := by
    have := Int.one_le_abs hne
    exact_mod_cast this
  have h2 : θ - k = ((K - q * k : ℤ) : ℝ) / q := by
    push_cast; rw [← hK]; field_simp
  rw [h2, abs_div, abs_of_pos hqR]
  exact div_le_div_of_nonneg_right h1 hqR.le

/-- If `R` is a set of primes, `|δ_p| < p`, and some `δ_p ≠ 0`, then
`dZ(∑_{p∈R} δ_p/p) ≥ 1/∏_{p∈R} p`. -/
lemma dZ_freq_ge (R : Finset ℕ) (hR : ∀ p ∈ R, p.Prime) (δ : ℕ → ℤ)
    (hδ : ∀ p ∈ R, |δ p| < p) (hne : ∃ p ∈ R, δ p ≠ 0) :
    1 / ((∏ p ∈ R, p : ℕ) : ℝ) ≤ dZ (∑ p ∈ R, (δ p : ℝ) / p) := by
  set q := ∏ p ∈ R, p
  have hq : 0 < q := Finset.prod_pos (fun p hp => (hR p hp).pos)
  set K : ℤ := ∑ p ∈ R, δ p * ∏ r ∈ R.erase p, (r : ℤ)
  apply dZ_ge_of_den _ q hq K
  · simp only [K, q]
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro p hp
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (hR p hp).ne_zero
    rw [← Finset.mul_prod_erase R (fun r => (r : ℝ)) hp]
    field_simp
  · obtain ⟨p₀, hp₀, hδ0⟩ := hne
    intro hdvd
    have hp₀prime : Prime (p₀ : ℤ) := Nat.prime_iff_prime_int.1 (hR p₀ hp₀)
    have h1 : (p₀ : ℤ) ∣ (q : ℤ) := by
      simp only [q]; push_cast
      exact Finset.dvd_prod_of_mem _ hp₀
    have h2 : (p₀ : ℤ) ∣ K := dvd_trans h1 hdvd
    have h3 : (p₀ : ℤ) ∣ K - δ p₀ * ∏ r ∈ R.erase p₀, (r : ℤ) := by
      simp only [K]
      rw [← Finset.add_sum_erase R _ hp₀, add_sub_cancel_left]
      apply Finset.dvd_sum; intro p hp
      apply Dvd.dvd.mul_left
      apply Finset.dvd_prod_of_mem
      exact Finset.mem_erase.2 ⟨(Finset.ne_of_mem_erase hp).symm, hp₀⟩
    have h4 : (p₀ : ℤ) ∣ δ p₀ * ∏ r ∈ R.erase p₀, (r : ℤ) := by
      have := dvd_sub h2 h3; simpa using this
    rcases hp₀prime.dvd_or_dvd h4 with h5 | h5
    · have := Int.eq_zero_of_abs_lt_dvd h5 (hδ p₀ hp₀)
      exact hδ0 this
    · obtain ⟨r, hr, hdr⟩ := hp₀prime.exists_mem_finset_dvd h5
      have hrp : r ≠ p₀ := Finset.ne_of_mem_erase hr
      have hr' : r ∈ R := Finset.mem_of_mem_erase hr
      have : p₀ ∣ r := Int.natCast_dvd_natCast.1 hdr
      have := (Nat.prime_dvd_prime_iff_eq (hR p₀ hp₀) (hR r hr')).1 this
      exact hrp this.symm

end Erdos452
