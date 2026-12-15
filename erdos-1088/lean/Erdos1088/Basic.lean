import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Basic notions: low-rank factorizations and row/column types
-/

open Finset

namespace Erdos1088

variable {α β : Type*}

/-- `M` has a factorization with `R` rank-one terms. -/
def RankLE (M : α → β → ℝ) (R : ℕ) : Prop :=
  ∃ (f : Fin R → α → ℝ) (g : Fin R → β → ℝ), ∀ i j, M i j = ∑ k, f k i * g k j

/-- A type is a function of the row alone or of the column alone. -/
abbrev Ty (α β : Type*) := (α → ℝ) ⊕ (β → ℝ)

/-- Evaluation of a type at an entry. -/
def ev : Ty α β → α → β → ℝ
  | Sum.inl f, i, _ => f i
  | Sum.inr g, _, j => g j

@[simp] lemma ev_inl (f : α → ℝ) (i : α) (j : β) : ev (Sum.inl f : Ty α β) i j = f i := rfl
@[simp] lemma ev_inr (g : β → ℝ) (i : α) (j : β) : ev (Sum.inr g : Ty α β) i j = g j := rfl

lemma RankLE.mono {M : α → β → ℝ} {R R' : ℕ} (h : RankLE M R) (hR : R ≤ R') : RankLE M R' := by
  obtain ⟨f, g, hfg⟩ := h
  refine ⟨fun k i => if hk : (k : ℕ) < R then f ⟨k, hk⟩ i else 0,
    fun k j => if hk : (k : ℕ) < R then g ⟨k, hk⟩ j else 0, fun i j => ?_⟩
  rw [hfg]
  set G : ℕ → ℝ := fun n => if hk : n < R then f ⟨n, hk⟩ i * g ⟨n, hk⟩ j else 0
  have e1 : ∑ k : Fin R, f k i * g k j = ∑ n ∈ Finset.range R, G n := by
    rw [← Fin.sum_univ_eq_sum_range G R]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [G, k.2]
  have e2 : ∑ k : Fin R', (if hk : (k : ℕ) < R then f ⟨k, hk⟩ i else 0) *
      (if hk : (k : ℕ) < R then g ⟨k, hk⟩ j else 0) = ∑ n ∈ Finset.range R', G n := by
    rw [← Fin.sum_univ_eq_sum_range G R']
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [G]
    split_ifs <;> simp
  rw [e1, e2, ← Finset.sum_range_add_sum_Ico _ hR]
  have h2 : ∑ k ∈ Finset.Ico R R', G k = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have : ¬ k < R := by simp at hk; omega
    simp [G, this]
  rw [h2, add_zero]

lemma RankLE.add {M N : α → β → ℝ} {a b : ℕ} (hM : RankLE M a) (hN : RankLE N b) :
    RankLE (fun i j => M i j + N i j) (a + b) := by
  obtain ⟨f, g, hfg⟩ := hM
  obtain ⟨f', g', hfg'⟩ := hN
  refine ⟨Fin.append f f', Fin.append g g', fun i j => ?_⟩
  dsimp only
  rw [hfg, hfg', Fin.sum_univ_add]
  simp [Fin.append_left, Fin.append_right]

lemma RankLE.mul {M N : α → β → ℝ} {a b : ℕ} (hM : RankLE M a) (hN : RankLE N b) :
    RankLE (fun i j => M i j * N i j) (a * b) := by
  obtain ⟨f, g, hfg⟩ := hM
  obtain ⟨f', g', hfg'⟩ := hN
  refine ⟨fun k i => f (finProdFinEquiv.symm k).1 i * f' (finProdFinEquiv.symm k).2 i,
    fun k j => g (finProdFinEquiv.symm k).1 j * g' (finProdFinEquiv.symm k).2 j, fun i j => ?_⟩
  dsimp only
  rw [hfg, hfg', Finset.sum_mul_sum,
    Equiv.sum_comp finProdFinEquiv.symm (fun p => f p.1 i * f' p.2 i * (g p.1 j * g' p.2 j)),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

lemma RankLE.scale {M : α → β → ℝ} {a : ℕ} (hM : RankLE M a) (φ : α → ℝ) (ψ : β → ℝ) :
    RankLE (fun i j => φ i * M i j * ψ j) a := by
  obtain ⟨f, g, hfg⟩ := hM
  refine ⟨fun k i => φ i * f k i, fun k j => g k j * ψ j, fun i j => ?_⟩
  dsimp only
  rw [hfg, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => by ring

lemma RankLE.prodRow (φ : α → ℝ) (ψ : β → ℝ) : RankLE (fun i j => φ i * ψ j) 1 :=
  ⟨fun _ i => φ i, fun _ j => ψ j, fun i j => by simp⟩

lemma rankLE_ev (t : Ty α β) : RankLE (fun i j => ev t i j) 1 := by
  rcases t with f | g
  · exact ⟨fun _ i => f i, fun _ _ => 1, fun i j => by simp⟩
  · exact ⟨fun _ _ => 1, fun _ j => g j, fun i j => by simp⟩

lemma rankLE_const (c : ℝ) : RankLE (fun (_ : α) (_ : β) => c) 1 :=
  ⟨fun _ _ => c, fun _ _ => 1, fun i j => by simp⟩

lemma RankLE.congr {M N : α → β → ℝ} {a : ℕ} (hM : RankLE M a) (h : ∀ i j, M i j = N i j) :
    RankLE N a := by
  obtain ⟨f, g, hfg⟩ := hM
  exact ⟨f, g, fun i j => by rw [← h, hfg]⟩

lemma RankLE.neg {M : α → β → ℝ} {a : ℕ} (hM : RankLE M a) : RankLE (fun i j => - M i j) a :=
  (hM.scale (fun _ => -1) (fun _ => 1)).congr (fun i j => by ring)

lemma RankLE.sub {M N : α → β → ℝ} {a b : ℕ} (hM : RankLE M a) (hN : RankLE N b) :
    RankLE (fun i j => M i j - N i j) (a + b) :=
  (hM.add hN.neg).congr (fun i j => by ring)

lemma rankLE_prod_finset {ι : Type*} (s : Finset ι) (M : ι → α → β → ℝ) (a : ℕ)
    (h : ∀ t ∈ s, RankLE (M t) a) : RankLE (fun i j => ∏ t ∈ s, M t i j) (a ^ s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (rankLE_const (α := α) (β := β) 1)
  | insert x s hx ih =>
    rw [Finset.card_insert_of_notMem hx, pow_succ]
    have h1 := ih (fun t ht => h t (Finset.mem_insert_of_mem ht))
    have h2 := h x (Finset.mem_insert_self x s)
    exact ((h1.mul h2).congr (fun i j => by rw [Finset.prod_insert hx]; ring))

/-- the transpose of a type -/
def Ty.swap : Ty α β → Ty β α := Sum.swap

@[simp] lemma ev_swap (t : Ty α β) (i : α) (j : β) : ev (Ty.swap t) j i = ev t i j := by
  rcases t with f | g <;> rfl

lemma RankLE.transpose {M : α → β → ℝ} {a : ℕ} (h : RankLE M a) : RankLE (fun j i => M i j) a := by
  obtain ⟨f, g, hfg⟩ := h
  exact ⟨g, f, fun j i => by dsimp only; rw [hfg]; exact Finset.sum_congr rfl fun k _ => mul_comm _ _⟩

end Erdos1088
