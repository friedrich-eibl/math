import Erdos452.F3
import Erdos452.F4
import Erdos452.F9
/-! # Active configurations and the Fourier expansion of `G_S(n)` -/
open Real Finset Complex
namespace Erdos452

open Classical

/-- Extension by zero of a dependent function on `S`. -/
def ext0 (S : Finset ℕ) (x : ∀ p ∈ S, ℕ) : ℕ → ℕ := fun p => if h : p ∈ S then x p h else 0

/-- Active configurations on `S`: `a p ∈ [1, p)` on `S`, zero outside. -/
noncomputable def Conf (S : Finset ℕ) : Finset (ℕ → ℕ) := (S.pi (fun p => Ico 1 p)).image (ext0 S)

lemma mem_Conf {S : Finset ℕ} {a : ℕ → ℕ} :
    a ∈ Conf S ↔ (∀ p ∈ S, a p ∈ Ico 1 p) ∧ ∀ p ∉ S, a p = 0 := by
  unfold Conf
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Finset.mem_pi] at hx
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · simp only [ext0, dif_pos hp]; exact hx p hp
    · simp only [ext0, dif_neg hp]
  · rintro ⟨h1, h2⟩
    refine ⟨fun p _ => a p, Finset.mem_pi.2 (fun p hp => h1 p hp), ?_⟩
    funext p
    by_cases hp : p ∈ S
    · simp only [ext0, dif_pos hp]
    · simp only [ext0, dif_neg hp]; exact (h2 p hp).symm

lemma ext0_inj (S : Finset ℕ) : Set.InjOn (ext0 S) (S.pi (fun p => Ico 1 p) : Set _) := by
  intro x _ y _ hxy
  funext p hp
  have := congrFun hxy p
  simpa [ext0, dif_pos hp] using this

/-- The frequency `θ_a = ∑_{p∈S} a_p / p`. -/
noncomputable def theta (S : Finset ℕ) (a : ℕ → ℕ) : ℝ := ∑ p ∈ S, (a p : ℝ) / p

lemma e_sum (S : Finset ℕ) (g : ℕ → ℝ) : ∏ p ∈ S, e (g p) = e (∑ p ∈ S, g p) := by
  classical
  induction S using Finset.induction with
  | empty => simp [e_zero]
  | insert q S hq ih => rw [Finset.prod_insert hq, Finset.sum_insert hq, ih, e_add]

lemma G_expand (h : ℕ) (w : ℕ → ℤ) (S : Finset ℕ) (hS : ∀ p ∈ S, 0 < p) (n : ℕ) :
    ((G h w S n : ℤ) : ℂ) = ∑ a ∈ Conf S, (∏ p ∈ S, cw h w p (a p)) * e (n * theta S a) := by
  unfold G
  push_cast
  have h1 : ∀ p ∈ S, ((f h w p n : ℂ) - (bw h w : ℂ)) = ∑ a ∈ Ico 1 p, cw h w p a * e (a * n / p) := by
    intro p hp
    have := f_sub_expand h w p n (hS p hp); push_cast at this; exact this
  rw [Finset.prod_congr rfl h1, Finset.prod_sum, Conf, Finset.sum_image (ext0_inj S)]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.prod_attach S (fun p => cw h w p (ext0 S x p)), theta, Finset.mul_sum, ← e_sum,
    ← Finset.prod_attach S (fun p => e (n * ((ext0 S x p : ℝ) / p))), ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  rintro ⟨p, hp⟩ _
  simp only [ext0, dif_pos hp]
  congr 2; ring

lemma norm_sum_G_le (h : ℕ) (w : ℕ → ℤ) (S : Finset ℕ) (hS : ∀ p ∈ S, 0 < p) (N : Finset ℕ) :
    |((∑ n ∈ N, G h w S n : ℤ) : ℝ)|
      ≤ ∑ a ∈ Conf S, (∏ p ∈ S, ‖cw h w p (a p)‖) * ‖∑ n ∈ N, e (n * theta S a)‖ := by
  have : |((∑ n ∈ N, G h w S n : ℤ) : ℝ)| = ‖((∑ n ∈ N, G h w S n : ℤ) : ℂ)‖ := by
    rw [← Complex.norm_intCast]
  rw [this]
  push_cast
  simp_rw [show ∀ n, ((G h w S n : ℤ) : ℂ) = _ from fun n => G_expand h w S hS n]
  rw [Finset.sum_comm]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [← Finset.mul_sum, norm_mul, norm_prod]

end Erdos452
