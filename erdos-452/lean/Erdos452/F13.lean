import Erdos452.F12
/-! # Splitting configurations on a disjoint union -/
open Real Finset
namespace Erdos452

open Classical

lemma sum_Conf_prod (S : Finset ℕ) (g : ℕ → ℕ → ℝ) :
    ∑ a ∈ Conf S, ∏ p ∈ S, g p (a p) = ∏ p ∈ S, ∑ a ∈ Ico 1 p, g p a := by
  rw [Finset.prod_sum, Conf, Finset.sum_image (ext0_inj S)]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.prod_attach S (fun p => g p (ext0 S x p))]
  apply Finset.prod_congr rfl
  rintro ⟨p, hp⟩ _
  simp only [ext0, dif_pos hp]

lemma Conf_union_mem {A B : Finset ℕ} (hAB : Disjoint A B) {a : ℕ → ℕ} (ha : a ∈ Conf (A ∪ B)) :
    a ∈ (Conf A ×ˢ Conf B).image (fun z => z.1 + z.2) := by
  rw [mem_Conf] at ha
  rw [Finset.mem_image]
  refine ⟨(fun p => if p ∈ A then a p else 0, fun p => if p ∈ B then a p else 0), ?_, ?_⟩
  · rw [Finset.mem_product, mem_Conf, mem_Conf]
    refine ⟨⟨fun p hp => ?_, fun p hp => ?_⟩, ⟨fun p hp => ?_, fun p hp => ?_⟩⟩
    · simp only [if_pos hp]; exact ha.1 p (Finset.mem_union_left _ hp)
    · simp only [if_neg hp]
    · simp only [if_pos hp]; exact ha.1 p (Finset.mem_union_right _ hp)
    · simp only [if_neg hp]
  · funext p
    simp only [Pi.add_apply]
    by_cases hA : p ∈ A
    · have hB : p ∉ B := Finset.disjoint_left.1 hAB hA
      simp [hA, hB]
    · by_cases hB : p ∈ B
      · simp [hA, hB]
      · simp only [hA, hB, if_false, add_zero]
        exact (ha.2 p (by simp [hA, hB])).symm

lemma theta_union {A B : Finset ℕ} (hAB : Disjoint A B) {x y : ℕ → ℕ} (hx : x ∈ Conf A)
    (hy : y ∈ Conf B) : theta (A ∪ B) (x + y) = theta A x + theta B y := by
  unfold theta
  rw [Finset.sum_union hAB]
  congr 1
  · apply Finset.sum_congr rfl; intro p hp
    have : y p = 0 := (mem_Conf.1 hy).2 p (Finset.disjoint_left.1 hAB hp)
    simp [this]
  · apply Finset.sum_congr rfl; intro p hp
    have : x p = 0 := (mem_Conf.1 hx).2 p (Finset.disjoint_right.1 hAB hp)
    simp [this]

lemma prod_union_conf {A B : Finset ℕ} (hAB : Disjoint A B) {x y : ℕ → ℕ} (hx : x ∈ Conf A)
    (hy : y ∈ Conf B) (g : ℕ → ℕ → ℝ) :
    ∏ p ∈ A ∪ B, g p ((x + y) p) = (∏ p ∈ A, g p (x p)) * ∏ p ∈ B, g p (y p) := by
  rw [Finset.prod_union hAB]
  congr 1
  · apply Finset.prod_congr rfl; intro p hp
    have : y p = 0 := (mem_Conf.1 hy).2 p (Finset.disjoint_left.1 hAB hp)
    simp [this]
  · apply Finset.prod_congr rfl; intro p hp
    have : x p = 0 := (mem_Conf.1 hx).2 p (Finset.disjoint_right.1 hAB hp)
    simp [this]

/-- The configuration sum over `A ∪ B` is at most the double sum over the two parts. -/
lemma conf_union_le {A B : Finset ℕ} (hAB : Disjoint A B) (c : ℕ → ℕ → ℝ) (hc : ∀ p a, 0 ≤ c p a)
    (F : ℝ → ℝ) (hF : ∀ u, 0 ≤ F u) :
    ∑ a ∈ Conf (A ∪ B), (∏ p ∈ A ∪ B, c p (a p)) * F (theta (A ∪ B) a)
      ≤ ∑ x ∈ Conf A, ∑ y ∈ Conf B,
          (∏ p ∈ A, c p (x p)) * (∏ p ∈ B, c p (y p)) * F (theta A x + theta B y) := by
  have hnn : ∀ a, 0 ≤ (∏ p ∈ A ∪ B, c p (a p)) * F (theta (A ∪ B) a) := fun a =>
    mul_nonneg (Finset.prod_nonneg fun p _ => hc p _) (hF _)
  calc _ ≤ ∑ a ∈ (Conf A ×ˢ Conf B).image (fun z => z.1 + z.2),
          (∏ p ∈ A ∪ B, c p (a p)) * F (theta (A ∪ B) a) :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun a ha => Conf_union_mem hAB ha) (fun a _ _ => hnn a)
    _ ≤ ∑ z ∈ Conf A ×ˢ Conf B, (∏ p ∈ A ∪ B, c p ((z.1 + z.2) p)) * F (theta (A ∪ B) (z.1 + z.2)) :=
        Finset.sum_image_le_of_nonneg (fun a _ => hnn a)
    _ = _ := by
        rw [Finset.sum_product]
        apply Finset.sum_congr rfl; intro x hx
        apply Finset.sum_congr rfl; intro y hy
        rw [prod_union_conf hAB hx hy, theta_union hAB hx hy]

end Erdos452
