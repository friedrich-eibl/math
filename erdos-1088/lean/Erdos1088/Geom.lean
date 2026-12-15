import Erdos1088.Comb3

/-!
# Euclidean geometry: the forbidden rectangle and dimension halving
-/

open Finset Module

namespace Erdos1088

open Classical in
/-- squared distance -/
noncomputable def sqd {V : Type*} [NormedAddCommGroup V] (x y : V) : ℝ := ‖x - y‖ ^ 2

lemma sqd_symm {V : Type*} [NormedAddCommGroup V] (x y : V) : sqd x y = sqd y x := by
  unfold sqd; rw [norm_sub_rev]

section space

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- the squared-distance matrix has rank at most `dim + 2` -/
lemma rank_sqd : RankLE (fun x y : V => sqd x y) (finrank ℝ V + 2) := by
  set b := stdOrthonormalBasis ℝ V
  have h1 : RankLE (fun x y : V => -2 * inner ℝ x y) (finrank ℝ V) := by
    refine ⟨fun i x => -2 * inner ℝ x (b i), fun i y => inner ℝ (b i) y, fun x y => ?_⟩
    dsimp only
    rw [← b.sum_inner_mul_inner x y, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have h2 := (h1.add (rankLE_ev (Sum.inl (fun x : V => ‖x‖ ^ 2) : Ty V V))).add
    (rankLE_ev (Sum.inr (fun y : V => ‖y‖ ^ 2) : Ty V V))
  refine h2.congr fun x y => ?_
  simp only [ev_inl, ev_inr, sqd, norm_sub_sq_real]
  ring

end space

/-- rainbow sets are preserved by injective maps that preserve the labels -/
lemma rb_image {A B : Type*} [DecidableEq A] [DecidableEq B] {D : A → A → ℝ} {D' : B → B → ℝ}
    (ψ : A → B) (hψ : Function.Injective ψ) (hD : ∀ x y, D' (ψ x) (ψ y) = D x y)
    {U : Finset A} (hU : Rb D U) : Rb D' (U.image ψ) := by
  intro x hx y hy u hu v hv hxy huv he
  rw [Finset.mem_image] at hx hy hu hv
  obtain ⟨x, hx, rfl⟩ := hx
  obtain ⟨y, hy, rfl⟩ := hy
  obtain ⟨u, hu, rfl⟩ := hu
  obtain ⟨v, hv, rfl⟩ := hv
  rw [hD, hD] at he
  rcases hU x hx y hy u hu v hv (fun h => hxy (h ▸ rfl)) (fun h => huv (h ▸ rfl)) he with h | h
  · exact Or.inl ⟨h.1 ▸ rfl, h.2 ▸ rfl⟩
  · exact Or.inr ⟨h.1 ▸ rfl, h.2 ▸ rfl⟩

open Classical in
/-- the dimension-uniform bound: every rainbow-`n`-free set in a Euclidean space of dimension
at most `d` has at most `B` points -/
def Good (n d B : ℕ) : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V],
    finrank ℝ V ≤ d → ∀ X : Finset V, (∀ U ⊆ X, U.card = n → ¬ Rb sqd U) → X.card ≤ B

lemma good_mono {n d B B' : ℕ} (h : Good n d B) (hB : B ≤ B') : Good n d B' :=
  fun V _ _ _ hV X hX => (h V hV X hX).trans hB

/-- dimension zero -/
lemma good_zero (n : ℕ) : Good n 0 1 := by
  intro V _ _ _ hV X _
  have h0 : finrank ℝ V = 0 := by omega
  have hz := (finrank_zero_iff_forall_zero).1 h0
  apply Finset.card_le_one.2
  intro a _ b _
  rw [hz a, hz b]

section embed

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

open Classical in
/-- a set lying in a translate of a subspace of dimension `k` obeys the `k`-dimensional bound -/
lemma embed_bound {n k h : ℕ} (hh : Good n k h) (E : Submodule ℝ V) (hE : finrank ℝ E ≤ k)
    (Y : Finset V) (hfree : ∀ U ⊆ Y, U.card = n → ¬ Rb sqd U) (y0 : V)
    (hY : ∀ y ∈ Y, y - y0 ∈ E) : Y.card ≤ h := by
  let f : Y → E := fun y => ⟨y.1 - y0, hY y.1 y.2⟩
  have hf : Function.Injective f := by
    intro a b hab
    have := congrArg Subtype.val hab
    simp only [f, sub_left_inj] at this
    exact Subtype.ext this
  set Z : Finset E := Y.attach.image f
  have hZc : Z.card = Y.card := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_attach]
  rw [← hZc]
  refine hh E hE Z ?_
  intro U hU hUc hrb
  let ψ : E → V := fun z => (z : V) + y0
  have hψ : Function.Injective ψ := by
    intro a b hab
    simp only [ψ, add_left_inj] at hab
    exact Subtype.ext hab
  have hψD : ∀ x y : E, sqd (ψ x) (ψ y) = sqd x y := by
    intro x y
    simp only [sqd, ψ, add_sub_add_right_eq_sub]
    rw [← Submodule.coe_sub, Submodule.coe_norm]
  refine hfree (U.image ψ) ?_ (by rw [Finset.card_image_of_injective _ hψ, hUc])
    (rb_image ψ hψ hψD hrb)
  intro x hx
  rw [Finset.mem_image] at hx
  obtain ⟨z, hz, rfl⟩ := hx
  have := hU hz
  rw [Finset.mem_image] at this
  obtain ⟨y, -, rfl⟩ := this
  simp [ψ, f]

open Classical in
/-- **the forbidden rectangle**: on a single-type rectangle one side lies in half the dimension -/
lemma geom_split {n d h : ℕ} (hh : Good n (d / 2) h) (hdim : finrank ℝ V ≤ d)
    (X : Finset V) (hfree : ∀ U ⊆ X, U.card = n → ¬ Rb sqd U)
    (U1 W1 : Finset V) (hU1 : U1 ⊆ X) (hW1 : W1 ⊆ X) (hU1ne : U1.Nonempty) (hW1ne : W1.Nonempty)
    (τ : Ty V V) (hag : ∀ a ∈ U1, ∀ b ∈ W1, sqd a b = ev τ a b) :
    U1.card ≤ h ∨ W1.card ≤ h := by
  obtain ⟨u0, hu0⟩ := hU1ne
  obtain ⟨w0, hw0⟩ := hW1ne
  have horth : ∀ a ∈ U1, ∀ b ∈ W1, inner ℝ (a - u0) (b - w0) = 0 := by
    intro a ha b hb
    have e0 : sqd a b - sqd u0 b - sqd a w0 + sqd u0 w0 = 0 := by
      rw [hag a ha b hb, hag u0 hu0 b hb, hag a ha w0 hw0, hag u0 hu0 w0 hw0]
      rcases τ with f | g <;> simp
    have key : sqd a b - sqd u0 b - sqd a w0 + sqd u0 w0 = -2 * inner ℝ (a - u0) (b - w0) := by
      simp only [sqd, norm_sub_sq_real, inner_sub_left, inner_sub_right, real_inner_comm u0 b,
        real_inner_comm a b, real_inner_comm a w0, real_inner_comm u0 w0]
      ring
    linarith
  set E1 := Submodule.span ℝ ((U1.image (· - u0) : Finset V) : Set V)
  set E2 := Submodule.span ℝ ((W1.image (· - w0) : Finset V) : Set V)
  have hortho : E1 ⟂ E2 := by
    rw [Submodule.isOrtho_span]
    intro x hx y hy
    rw [Finset.mem_coe, Finset.mem_image] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact horth a ha b hb
  have hle : E1 ≤ E2ᗮ := hortho.le
  have h1 : finrank ℝ E1 ≤ finrank ℝ E2ᗮ := Submodule.finrank_mono hle
  have h2 := Submodule.finrank_add_finrank_orthogonal E2
  have hmemU : ∀ y ∈ U1, y - u0 ∈ E1 := fun y hy =>
    Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hy))
  have hmemW : ∀ y ∈ W1, y - w0 ∈ E2 := fun y hy =>
    Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hy))
  by_cases hE1 : finrank ℝ E1 ≤ d / 2
  · exact Or.inl (embed_bound hh E1 hE1 U1 (fun U hU => hfree U (hU.trans hU1)) u0 hmemU)
  · refine Or.inr (embed_bound hh E2 (by omega) W1 (fun U hU => hfree U (hU.trans hW1)) w0 hmemW)

end embed

/-- **the induction step in the dimension** -/
theorem good_step (n h d : ℕ) (hn : 1 ≤ n) (hh : Good n (d / 2) h) :
    Good n d (Gc (d + 2) n (n - 1) * max (cost3 (Kn n) (d + 2) * h) 1) := by
  classical
  intro V _ _ _ hdim X hfree
  have hD : RankLE (fun x y : V => sqd x y) (d + 2) := rank_sqd.mono (by omega)
  apply comb_main sqd sqd_symm (d + 2) hD X n _ hn hfree
  intro U hU W' hW' T hT hcov
  by_contra hcon
  push_neg at hcon
  have hUne : U.Nonempty := Finset.card_pos.1 (by omega)
  have hWne : W'.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨U1, W1, hsub, τ, -, hagree⟩ :=
    thm3 sqd (d + 2) hD (Kn n) T hT U W' hUne hWne hcov
  obtain ⟨hU1, hW1, hU1ne, hW1ne, hUc, hWc⟩ := hsub
  rcases geom_split hh hdim X hfree U1 W1 (hU1.trans hU) (hW1.trans hW') hU1ne hW1ne τ hagree
    with h1 | h1
  · have := Nat.mul_le_mul_left (cost3 (Kn n) (d + 2)) h1
    omega
  · have := Nat.mul_le_mul_left (cost3 (Kn n) (d + 2)) h1
    omega

end Erdos1088
