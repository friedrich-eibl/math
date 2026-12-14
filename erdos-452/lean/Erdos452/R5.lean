import Erdos452.R4
import Erdos452.S2
import Erdos452.F22
open Real Finset Polynomial
namespace Erdos452

lemma Nset_nonempty (t : ℕ) (ht : 1 ≤ t) (x : ℝ) (hx : OnScale t x) : (Nset x (hh t)).Nonempty := by
  obtain ⟨hx1, -⟩ := hx
  have hh2 : (hh t : ℝ) < 2 ^ t := by exact_mod_cast hh_lt t ht
  have h2t : (2:ℝ) ^ t ≤ 2 ^ (2 ^ t) := pow_le_pow_right₀ (by norm_num) (Nat.lt_two_pow_self).le
  have hx0 : 0 ≤ x := by have : (0:ℝ) ≤ 2 ^ t := by positivity
                         linarith
  refine ⟨⌊x⌋₊, ?_⟩
  simp only [Nset, Finset.mem_filter, Finset.mem_range]
  refine ⟨?_, (Nat.lt_floor_add_one x).le, ?_⟩
  · have : ⌊x⌋₊ ≤ ⌊2 * x⌋₊ := Nat.floor_le_floor (by linarith)
    omega
  · have := Nat.floor_le hx0; linarith

lemma Tset_nonempty (t : ℕ) (hsup : ∀ j < J t, m t ≤ (Pset t j).card) : (Tset t).Nonempty := by
  unfold Tset
  rw [Fintype.piFinset_nonempty]
  intro j
  exact Finset.powersetCard_nonempty.2 (hsup j j.2)

theorem reduction' : ∃ t₀ : ℕ, ∀ t ≥ t₀, ∀ x : ℝ, OnScale t x →
    ∃ n ∈ Nset x (hh t), ∃ T ∈ Tset t, ∀ i, 1 ≤ i → i ≤ hh t → t + 1 ≤ Ncount t T n i := by
  obtain ⟨ta, hav⟩ := averaging'
  obtain ⟨ts, hsup⟩ := supply'
  refine ⟨max (max ta ts) 20, fun t ht x hx => ?_⟩
  have ht1 : 1 ≤ t := by omega
  have ht20 : 20 ≤ t := by omega
  by_contra hcon
  push Not at hcon
  set h := hh t with hhdef
  have hh1 : 1 ≤ h := hh_pos t ht20
  have hMh := M_ge t
  have hMt : t ≤ M t := by nlinarith
  set C : ℤ := ((Nset x h).card * (Tset t).card : ℤ) with hC
  have hCpos : 0 < C := by
    have h1 := (Nset_nonempty t ht1 x hx).card_pos
    have h2 := (Tset_nonempty t (fun j hj => (hsup t (by omega) j hj).1)).card_pos
    rw [hC]; positivity
  -- products
  set P1 : ℕ → (Fin (J t) → Finset ℕ) → ℤ := fun n T => ∏ p ∈ Tunion t T, f h unmarked p n
  set P2 : ℕ → ℕ → (Fin (J t) → Finset ℕ) → ℤ :=
    fun i₀ n T => ∏ p ∈ Tunion t T, f h (marked i₀) p n
  have hP1 : ∀ n T, 0 ≤ P1 n T := fun n T => Finset.prod_nonneg (fun p _ => f_unmarked_nonneg h p n)
  have hP2 : ∀ i₀ ∈ Icc 1 h, ∀ n, ∀ T ∈ Tset t,
      P2 i₀ n T = P1 n T * 4 ^ (M t - Ncount t T n i₀) := by
    intro i₀ hi₀ n T hT
    simp only [P2, P1]
    rw [prod_marked h n i₀ hi₀ _ (fun p hp => big_of_Tunion ht1 hT hp)]
    congr 2
    have := Finset.card_filter_add_card_filter_not (s := Tunion t T) (fun p => p ∣ n + i₀)
    rw [card_Tunion ht1 hT] at this
    unfold Ncount; omega
  have hpt : ∀ n ∈ Nset x h, ∀ T ∈ Tset t,
      4 ^ (M t - t) * P1 n T ≤ ∑ i₀ ∈ Icc 1 h, P2 i₀ n T := by
    intro n hn T hT
    obtain ⟨i, hi1, hih, hlt⟩ := hcon n hn T hT
    have hiI : i ∈ Icc 1 h := Finset.mem_Icc.2 ⟨hi1, hih⟩
    have hnn : ∀ i₀ ∈ Icc 1 h, 0 ≤ P2 i₀ n T := by
      intro i₀ hi₀; rw [hP2 i₀ hi₀ n T hT]; exact mul_nonneg (hP1 n T) (by positivity)
    calc 4 ^ (M t - t) * P1 n T ≤ P1 n T * 4 ^ (M t - Ncount t T n i) := by
          rw [mul_comm]
          apply mul_le_mul_of_nonneg_left _ (hP1 n T)
          exact pow_le_pow_right₀ (by norm_num) (by omega)
      _ = P2 i n T := (hP2 i hiI n T hT).symm
      _ ≤ ∑ i₀ ∈ Icc 1 h, P2 i₀ n T := Finset.single_le_sum hnn hiI
  -- summed
  have hsum : 4 ^ (M t - t) * (Dpoly t x unmarked).eval 1
      ≤ ∑ i₀ ∈ Icc 1 h, (Dpoly t x (marked i₀)).eval 1 := by
    simp only [eval_one_Dpoly]
    rw [Finset.mul_sum]
    calc ∑ n ∈ Nset x h, 4 ^ (M t - t) * ∑ T ∈ Tset t, P1 n T
        = ∑ n ∈ Nset x h, ∑ T ∈ Tset t, 4 ^ (M t - t) * P1 n T := by
          apply Finset.sum_congr rfl; intro n _; rw [Finset.mul_sum]
      _ ≤ ∑ n ∈ Nset x h, ∑ T ∈ Tset t, ∑ i₀ ∈ Icc 1 h, P2 i₀ n T := by
          apply Finset.sum_le_sum; intro n hn
          apply Finset.sum_le_sum; intro T hT
          exact hpt n hn T hT
      _ = ∑ i₀ ∈ Icc 1 h, ∑ n ∈ Nset x h, ∑ T ∈ Tset t, P2 i₀ n T := by
          rw [Finset.sum_congr rfl (fun n _ => Finset.sum_comm)]
          exact Finset.sum_comm
  -- averaging bounds
  have hav1 := hav t (by omega) x hx unmarked (Or.inl rfl)
  have hb1 := (eval_bounds t ht1 x unmarked hav1).1
  rw [bw_unmarked] at hb1
  have hb2 : ∀ i₀ ∈ Icc 1 h, 2 * (M t : ℤ) * (Dpoly t x (marked i₀)).eval 1
      ≤ (2 * (M t : ℤ) + 1) * (C * (4 * (h:ℤ) - 3) ^ (M t)) := by
    intro i₀ hi₀
    have hav2 := hav t (by omega) x hx (marked i₀) (Or.inr ⟨i₀, hi₀, rfl⟩)
    have := (eval_bounds t ht1 x (marked i₀) hav2).2
    rwa [bw_marked h i₀ hi₀] at this
  -- combine
  have hchain : 4 ^ (M t - t) * ((2 * (M t : ℤ) - 1) * (C * (h:ℤ) ^ (M t)))
      ≤ (h:ℤ) * ((2 * (M t : ℤ) + 1) * (C * (4 * (h:ℤ) - 3) ^ (M t))) := by
    have hpow : (0:ℤ) ≤ 4 ^ (M t - t) := by positivity
    have hM0 : (0:ℤ) ≤ 2 * M t := by positivity
    calc 4 ^ (M t - t) * ((2 * (M t : ℤ) - 1) * (C * (h:ℤ) ^ (M t)))
        ≤ 4 ^ (M t - t) * (2 * (M t : ℤ) * (Dpoly t x unmarked).eval 1) :=
          mul_le_mul_of_nonneg_left hb1 hpow
      _ = 2 * (M t : ℤ) * (4 ^ (M t - t) * (Dpoly t x unmarked).eval 1) := by ring
      _ ≤ 2 * (M t : ℤ) * ∑ i₀ ∈ Icc 1 h, (Dpoly t x (marked i₀)).eval 1 :=
          mul_le_mul_of_nonneg_left hsum hM0
      _ = ∑ i₀ ∈ Icc 1 h, 2 * (M t : ℤ) * (Dpoly t x (marked i₀)).eval 1 := by rw [Finset.mul_sum]
      _ ≤ ∑ _i₀ ∈ Icc 1 h, (2 * (M t : ℤ) + 1) * (C * (4 * (h:ℤ) - 3) ^ (M t)) :=
          Finset.sum_le_sum hb2
      _ = (h:ℤ) * ((2 * (M t : ℤ) + 1) * (C * (4 * (h:ℤ) - 3) ^ (M t))) := by simp
  -- cancel C and pass to the inequality (4h)^M ≤ 3·4^t·h·(4h-3)^M
  have hM1 : 1 ≤ M t := by nlinarith
  have hkey : ((4 * h : ℕ) : ℤ) ^ (M t) ≤ 3 * 4 ^ t * h * ((4 * h - 3 : ℕ) : ℤ) ^ (M t) := by
    have e3 : ((4 * h - 3 : ℕ) : ℤ) = 4 * (h:ℤ) - 3 := by push_cast [Nat.cast_sub (by omega : 3 ≤ 4 * h)]; ring
    rw [e3]; push_cast
    have hA : (0:ℤ) ≤ (4 * (h:ℤ) - 3) ^ (M t) := pow_nonneg (by omega) _
    have h4 : (4:ℤ) ^ (M t) = 4 ^ (M t - t) * 4 ^ t := by rw [← pow_add]; congr 1; omega
    have hmul : (4 * (h:ℤ)) ^ (M t) = 4 ^ (M t - t) * 4 ^ t * (h:ℤ) ^ (M t) := by rw [mul_pow, h4]
    have hpow : (0:ℤ) < 4 ^ (M t - t) := by positivity
    -- divide hchain by C > 0
    have hc2 : 4 ^ (M t - t) * ((2 * (M t : ℤ) - 1) * (h:ℤ) ^ (M t))
        ≤ (h:ℤ) * ((2 * (M t : ℤ) + 1) * (4 * (h:ℤ) - 3) ^ (M t)) := by
      have : C * (4 ^ (M t - t) * ((2 * (M t : ℤ) - 1) * (h:ℤ) ^ (M t)))
          ≤ C * ((h:ℤ) * ((2 * (M t : ℤ) + 1) * (4 * (h:ℤ) - 3) ^ (M t))) := by
        calc _ = 4 ^ (M t - t) * ((2 * (M t : ℤ) - 1) * (C * (h:ℤ) ^ (M t))) := by ring
          _ ≤ _ := hchain
          _ = _ := by ring
      exact le_of_mul_le_mul_left this hCpos
    have hM1' : (1:ℤ) ≤ M t := by exact_mod_cast hM1
    have h3 : (2 * (M t : ℤ) + 1) ≤ 3 * (2 * (M t : ℤ) - 1) := by linarith
    have hP : (0:ℤ) ≤ (h:ℤ) * (4 * (h:ℤ) - 3) ^ (M t) := mul_nonneg (by positivity) hA
    have hB : (0:ℤ) ≤ (h:ℤ) ^ (M t) := by positivity
    rw [hmul]
    have h4t : (0:ℤ) < 4 ^ t := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h3 hP, mul_le_mul_of_nonneg_left hc2 h4t.le]
  have hkeyR : ((4 * h : ℕ) : ℝ) ^ (M t) ≤ 3 * 4 ^ t * h * ((4 * h - 3 : ℕ) : ℝ) ^ (M t) := by
    exact_mod_cast hkey
  exact exp_contra t h (M t) ht1 hh1 (hh_lt t ht1) hMh hkeyR

end Erdos452
