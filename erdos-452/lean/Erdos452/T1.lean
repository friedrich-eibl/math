import Erdos452.Skeleton
open Real Finset
namespace Erdos452

theorem onScale_exists' (x : ℝ) (hx : 4 ≤ x) : ∃ t : ℕ, OnScale t x := by
  set N := ⌊x⌋₊ with hN
  have hN4 : 4 ≤ N := Nat.le_floor (by exact_mod_cast hx)
  set k := Nat.log 2 N with hkdef
  have hk1 : 2 ^ k ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hk2 : N < 2 ^ (k+1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have hk0 : k ≠ 0 := by
    intro h; rw [h] at hk2; simp at hk2; omega
  refine ⟨Nat.log 2 k, ?_, ?_⟩
  · have h1 : 2 ^ Nat.log 2 k ≤ k := Nat.pow_log_le_self 2 hk0
    calc (2:ℝ)^(2^Nat.log 2 k) ≤ (2:ℝ)^k := pow_le_pow_right₀ (by norm_num) h1
      _ = ((2^k : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (N:ℝ) := by exact_mod_cast hk1
      _ ≤ x := Nat.floor_le (by linarith)
  · have h2 : k < 2 ^ (Nat.log 2 k + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
    calc x < (N:ℝ) + 1 := Nat.lt_floor_add_one x
      _ ≤ ((2^(k+1) : ℕ) : ℝ) := by exact_mod_cast hk2
      _ = (2:ℝ)^(k+1) := by push_cast; rfl
      _ ≤ (2:ℝ)^(2^(Nat.log 2 k + 1)) := pow_le_pow_right₀ (by norm_num) h2

end Erdos452
