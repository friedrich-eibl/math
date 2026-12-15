import Erdos1088.Halves

/-!
# An elementary Grothendieck-type rounding

If `xᵀ B y ≤ D` for all `x, y` in the cube, then `∑ B_ij ⟪a_i, c_j⟫ ≤ 128 D` for all
families of vectors of norm at most one.  The proof averages over random signs and
truncates, using only the second and fourth moments of Rademacher sums, together with
a bootstrap on the best constant.
-/

open Finset

namespace Erdos1088

/-- `±1` -/
def sb (b : Bool) : ℝ := if b then 1 else -1

/-- Rademacher sum -/
def rsum {n : ℕ} (a : Fin n → ℝ) (ω : Fin n → Bool) : ℝ := ∑ k, a k * sb (ω k)

lemma sum_cons_split {n : ℕ} (F : (Fin (n+1) → Bool) → ℝ) :
    ∑ ω, F ω = ∑ ω' : Fin n → Bool, (F (Fin.cons true ω') + F (Fin.cons false ω')) := by
  rw [← (Fin.consEquiv (fun _ => Bool)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω' _ => ?_
  rw [Fintype.sum_bool]
  rfl

lemma rsum_cons {n : ℕ} (a : Fin (n+1) → ℝ) (b : Bool) (ω' : Fin n → Bool) :
    rsum a (Fin.cons b ω') = a 0 * sb b + rsum (fun k => a k.succ) ω' := by
  unfold rsum
  rw [Fin.sum_univ_succ]
  simp

lemma moment2 : ∀ (n : ℕ) (a c : Fin n → ℝ),
    ∑ ω, rsum a ω * rsum c ω = 2 ^ n * ∑ k, a k * c k
  | 0, a, c => by simp [rsum]
  | n + 1, a, c => by
    rw [sum_cons_split]
    simp only [rsum_cons, sb, if_true, Bool.false_eq_true, if_false]
    have h := moment2 n (fun k => a k.succ) (fun k => c k.succ)
    have : ∀ ω' : Fin n → Bool,
        (a 0 * 1 + rsum (fun k => a k.succ) ω') * (c 0 * 1 + rsum (fun k => c k.succ) ω') +
        (a 0 * -1 + rsum (fun k => a k.succ) ω') * (c 0 * -1 + rsum (fun k => c k.succ) ω') =
        2 * (a 0 * c 0) + 2 * (rsum (fun k => a k.succ) ω' * rsum (fun k => c k.succ) ω') := by
      intro ω'; ring
    rw [Finset.sum_congr rfl (fun ω' _ => this ω'), Finset.sum_add_distrib]
    have e2 : ∑ ω' : Fin n → Bool, 2 * (rsum (fun k => a k.succ) ω' * rsum (fun k => c k.succ) ω') =
        2 * ∑ ω' : Fin n → Bool, rsum (fun k => a k.succ) ω' * rsum (fun k => c k.succ) ω' := by
      rw [Finset.mul_sum]
    rw [e2, h, Fin.sum_univ_succ]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring

lemma moment4 : ∀ (n : ℕ) (a : Fin n → ℝ),
    ∑ ω, rsum a ω ^ 4 ≤ 3 * 2 ^ n * (∑ k, a k ^ 2) ^ 2
  | 0, a => by simp [rsum]
  | n + 1, a => by
    rw [sum_cons_split]
    simp only [rsum_cons, sb, if_true, Bool.false_eq_true, if_false]
    have h4 := moment4 n (fun k => a k.succ)
    have h2 := moment2 n (fun k => a k.succ) (fun k => a k.succ)
    set Y := fun ω' => rsum (fun k => a k.succ) ω'
    have : ∀ ω' : Fin n → Bool, (a 0 * 1 + Y ω') ^ 4 + (a 0 * -1 + Y ω') ^ 4 =
        2 * a 0 ^ 4 + 12 * a 0 ^ 2 * (Y ω' * Y ω') + 2 * Y ω' ^ 4 := by
      intro ω'; ring
    rw [Finset.sum_congr rfl (fun ω' _ => this ω'), Finset.sum_add_distrib,
      Finset.sum_add_distrib]
    have e2 : ∑ ω' : Fin n → Bool, 12 * a 0 ^ 2 * (Y ω' * Y ω') =
        12 * a 0 ^ 2 * ∑ ω' : Fin n → Bool, Y ω' * Y ω' := by rw [Finset.mul_sum]
    have e3 : ∑ ω' : Fin n → Bool, 2 * Y ω' ^ 4 = 2 * ∑ ω' : Fin n → Bool, Y ω' ^ 4 := by
      rw [Finset.mul_sum]
    rw [e2, e3, h2, Fin.sum_univ_succ]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    set S := ∑ k : Fin n, a k.succ ^ 2
    have hS : 0 ≤ S := Finset.sum_nonneg fun k _ => sq_nonneg _
    have hS' : ∑ k : Fin n, a k.succ * a k.succ = S := by
      simp only [S, sq]
    rw [hS']
    have hY4 : ∑ ω' : Fin n → Bool, Y ω' ^ 4 ≤ 3 * 2 ^ n * S ^ 2 := h4
    have hp : (0 : ℝ) < 2 ^ n := by positivity
    have ha : 0 ≤ a 0 ^ 2 := sq_nonneg _
    have key : 3 * 2 ^ (n + 1) * (a 0 ^ 2 + S) ^ 2 =
        6 * 2 ^ n * a 0 ^ 4 + 12 * a 0 ^ 2 * (2 ^ n * S) + 6 * 2 ^ n * S ^ 2 := by ring
    rw [key]
    have : 0 ≤ (2:ℝ) ^ n * a 0 ^ 4 := by positivity
    linarith

/-- truncation at level 8 -/
noncomputable def clip (x : ℝ) : ℝ := max (-8) (min 8 x)
/-- the tail beyond the truncation level -/
noncomputable def tl (x : ℝ) : ℝ := x - clip x

lemma abs_clip_le (x : ℝ) : |clip x| ≤ 8 := by
  unfold clip; rw [abs_le]; constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

lemma clip_sq_le (x : ℝ) : clip x ^ 2 ≤ x ^ 2 := by
  unfold clip
  rcases le_total x 8 with h | h <;> rcases le_total x (-8) with h' | h'
  · rw [min_eq_right h, max_eq_left h']; nlinarith
  · rw [min_eq_right h, max_eq_right h']
  · linarith
  · rw [min_eq_left h, max_eq_right (by norm_num)]; nlinarith

lemma tl_sq_le (x : ℝ) : tl x ^ 2 ≤ x ^ 4 / 64 := by
  unfold tl clip
  rcases le_total x 8 with h | h <;> rcases le_total x (-8) with h' | h'
  · rw [min_eq_right h, max_eq_left h']; nlinarith [sq_nonneg (x + 8), sq_nonneg x]
  · rw [min_eq_right h, max_eq_right h']; simp; positivity
  · linarith
  · rw [min_eq_left h, max_eq_right (by norm_num)]; nlinarith [sq_nonneg (x - 8), sq_nonneg x]

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- the statement that the constant `κ` works for `B`, uniformly over dimensions -/
def GP (B : α → β → ℝ) (I : Finset α) (J : Finset β) (D κ : ℝ) : Prop :=
  ∀ (n : ℕ) (a : α → Fin n → ℝ) (c : β → Fin n → ℝ),
    (∀ i ∈ I, ∑ k, a i k ^ 2 ≤ 1) → (∀ j ∈ J, ∑ k, c j k ^ 2 ≤ 1) →
    ∑ i ∈ I, ∑ j ∈ J, B i j * (∑ k, a i k * c j k) ≤ κ * D

lemma inner_abs_le {n : ℕ} (u v : Fin n → ℝ) (hu : ∑ k, u k ^ 2 ≤ 1) (hv : ∑ k, v k ^ 2 ≤ 1) :
    |∑ k, u k * v k| ≤ 1 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have h0 : 0 ≤ ∑ k, u k ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : 0 ≤ ∑ k, v k ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have : (∑ k, u k * v k) ^ 2 ≤ 1 := by nlinarith
  rw [abs_le]; constructor <;> nlinarith

section boot

variable (B : α → β → ℝ) (I : Finset α) (J : Finset β) (D : ℝ)
  (hD : ∀ x y, (∀ i ∈ I, |x i| ≤ 1) → (∀ j ∈ J, |y j| ≤ 1) → bil B I J x y ≤ D)
include hD

lemma D_nonneg : 0 ≤ D := by
  have := hD (fun _ => 0) (fun _ => 0) (by simp) (by simp)
  simpa [bil] using this

lemma GP.mono {κ κ' : ℝ} (h : GP B I J D κ) (hk : κ ≤ κ') : GP B I J D κ' := by
  intro n a c ha hc
  have := h n a c ha hc
  have := D_nonneg B I J D hD
  nlinarith

lemma abs_B_le (i : α) (hi : i ∈ I) (j : β) (hj : j ∈ J) : |B i j| ≤ D := by
  have key : ∀ s : ℝ, |s| ≤ 1 →
      bil B I J (fun i' => if i' = i then s else 0) (fun j' => if j' = j then 1 else 0) =
      s * B i j := by
    intro s _
    unfold bil
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp; ring
      · intro b _ hb; simp [hb]
      · intro h; exact absurd hj h
    · intro b _ hb
      exact Finset.sum_eq_zero fun j' _ => by simp [hb]
    · intro h; exact absurd hi h
  have hy : ∀ j' ∈ J, |(fun j' => if j' = j then (1:ℝ) else 0) j'| ≤ 1 := by
    intro j' _; show |(if j' = j then (1:ℝ) else 0)| ≤ 1; split_ifs <;> simp
  have h1 := hD (fun i' => if i' = i then (1:ℝ) else 0) _
    (fun i' _ => by show |(if i' = i then (1:ℝ) else 0)| ≤ 1; split_ifs <;> simp) hy
  have h2 := hD (fun i' => if i' = i then (-1:ℝ) else 0) _
    (fun i' _ => by show |(if i' = i then (-1:ℝ) else 0)| ≤ 1; split_ifs <;> simp) hy
  rw [key 1 (by simp)] at h1
  rw [key (-1) (by simp)] at h2
  rw [abs_le]; constructor <;> linarith

lemma GP_base : GP B I J D ((I.card : ℝ) * J.card) := by
  intro n a c ha hc
  calc ∑ i ∈ I, ∑ j ∈ J, B i j * (∑ k, a i k * c j k)
      ≤ ∑ i ∈ I, ∑ j ∈ J, D := by
        refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
        have h1 := abs_B_le B I J D hD i hi j hj
        have h2 := inner_abs_le (a i) (c j) (ha i hi) (hc j hj)
        calc B i j * (∑ k, a i k * c j k) ≤ |B i j * (∑ k, a i k * c j k)| := le_abs_self _
          _ = |B i j| * |∑ k, a i k * c j k| := abs_mul _ _
          _ ≤ D * 1 := mul_le_mul h1 h2 (abs_nonneg _) (D_nonneg B I J D hD)
          _ = D := mul_one _
    _ = (I.card : ℝ) * J.card * D := by simp [Finset.sum_const]; ring

lemma GP_step (κ : ℝ) (h : GP B I J D κ) : GP B I J D (64 + κ / 2) := by
  intro n a c ha hc
  have hD0 := D_nonneg B I J D hD
  set N : ℝ := 2 ^ n with hN
  have hNpos : 0 < N := by positivity
  set X := fun i ω => rsum (a i) ω
  set Y := fun j ω => rsum (c j) ω
  have hcardΩ : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
  let e : (Fin n → Bool) ≃ Fin (2 ^ n) := Fintype.equivFinOfCardEq hcardΩ
  have hsqN : Real.sqrt N ^ 2 = N := Real.sq_sqrt hNpos.le
  have hsqNpos : 0 < Real.sqrt N := Real.sqrt_pos.2 hNpos
  -- inner products as averages
  have hinner : ∀ i j, ∑ k, a i k * c j k = (∑ ω, X i ω * Y j ω) / N := by
    intro i j; rw [moment2, ← hN]; field_simp
  -- generic use of the hypothesis on lifted vectors
  have lift : ∀ (u : α → (Fin n → Bool) → ℝ) (v : β → (Fin n → Bool) → ℝ),
      (∀ i ∈ I, ∑ ω, u i ω ^ 2 ≤ N) → (∀ j ∈ J, ∑ ω, v j ω ^ 2 ≤ N) →
      ∑ i ∈ I, ∑ j ∈ J, B i j * (∑ ω, u i ω * v j ω) ≤ κ * D * N := by
    intro u v hu hv
    have := h (2 ^ n) (fun i t => u i (e.symm t) / Real.sqrt N)
      (fun j t => v j (e.symm t) / Real.sqrt N) ?_ ?_
    · have e1 : ∀ i j, ∑ t, u i (e.symm t) / Real.sqrt N * (v j (e.symm t) / Real.sqrt N) =
          (∑ ω, u i ω * v j ω) / N := by
        intro i j
        rw [Equiv.sum_comp e.symm (fun ω => u i ω / Real.sqrt N * (v j ω / Real.sqrt N)),
          Finset.sum_div]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [div_mul_div_comm, Real.mul_self_sqrt hNpos.le]
      simp only [e1] at this
      have e2 : ∑ i ∈ I, ∑ j ∈ J, B i j * ((∑ ω, u i ω * v j ω) / N) =
          (∑ i ∈ I, ∑ j ∈ J, B i j * (∑ ω, u i ω * v j ω)) / N := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [e2, div_le_iff₀ hNpos] at this
      exact this
    · intro i hi
      rw [Equiv.sum_comp e.symm (fun ω => (u i ω / Real.sqrt N) ^ 2)]
      simp only [div_pow, hsqN, ← Finset.sum_div]
      rw [div_le_one hNpos]; exact hu i hi
    · intro j hj
      rw [Equiv.sum_comp e.symm (fun ω => (v j ω / Real.sqrt N) ^ 2)]
      simp only [div_pow, hsqN, ← Finset.sum_div]
      rw [div_le_one hNpos]; exact hv j hj
  -- moment bounds
  have hX2 : ∀ i ∈ I, ∑ ω, X i ω ^ 2 ≤ N := by
    intro i hi
    have := moment2 n (a i) (a i)
    simp only [← sq] at this
    simp only [X]; rw [this]
    have := ha i hi
    nlinarith
  have hY2 : ∀ j ∈ J, ∑ ω, Y j ω ^ 2 ≤ N := by
    intro j hj
    have := moment2 n (c j) (c j)
    simp only [← sq] at this
    simp only [Y]; rw [this]
    have := hc j hj
    nlinarith
  have htail : ∀ (w : Fin n → ℝ), ∑ k, w k ^ 2 ≤ 1 → ∑ ω, (4 * tl (rsum w ω)) ^ 2 ≤ N := by
    intro w hw
    have h4 := moment4 n w
    have h0 : 0 ≤ ∑ k, w k ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc ∑ ω, (4 * tl (rsum w ω)) ^ 2 ≤ ∑ ω, rsum w ω ^ 4 / 4 := by
          refine Finset.sum_le_sum fun ω _ => ?_
          have := tl_sq_le (rsum w ω); nlinarith
      _ = (∑ ω, rsum w ω ^ 4) / 4 := by rw [Finset.sum_div]
      _ ≤ (3 * 2 ^ n * (∑ k, w k ^ 2) ^ 2) / 4 := by gcongr
      _ ≤ N := by
          rw [hN]; have : (∑ k, w k ^ 2) ^ 2 ≤ 1 := by nlinarith
          nlinarith [show (0:ℝ) < 2 ^ n by positivity]
  have hclip : ∀ i ∈ I, ∑ ω, clip (X i ω) ^ 2 ≤ N := fun i hi =>
    (Finset.sum_le_sum fun ω _ => clip_sq_le _).trans (hX2 i hi)
  -- the three terms
  have T2 := lift (fun i ω => 4 * tl (X i ω)) Y (fun i hi => htail (a i) (ha i hi)) hY2
  have T3 := lift (fun i ω => clip (X i ω)) (fun j ω => 4 * tl (Y j ω)) hclip
    (fun j hj => htail (c j) (hc j hj))
  have T1 : ∀ ω, ∑ i ∈ I, ∑ j ∈ J, B i j * (clip (X i ω) * clip (Y j ω)) ≤ 64 * D := by
    intro ω
    have := hD (fun i => clip (X i ω) / 8) (fun j => clip (Y j ω) / 8)
      (fun i _ => by rw [abs_div]; have := abs_clip_le (X i ω); norm_num; linarith)
      (fun j _ => by rw [abs_div]; have := abs_clip_le (Y j ω); norm_num; linarith)
    unfold bil at this
    have e : ∑ i ∈ I, ∑ j ∈ J, B i j * (clip (X i ω) * clip (Y j ω)) =
        64 * ∑ i ∈ I, ∑ j ∈ J, B i j * (clip (X i ω) / 8) * (clip (Y j ω) / 8) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [e]; linarith
  have T1' : ∑ i ∈ I, ∑ j ∈ J, B i j * (∑ ω, clip (X i ω) * clip (Y j ω)) ≤ 64 * D * N := by
    have e : ∑ i ∈ I, ∑ j ∈ J, B i j * (∑ ω, clip (X i ω) * clip (Y j ω)) =
        ∑ ω, ∑ i ∈ I, ∑ j ∈ J, B i j * (clip (X i ω) * clip (Y j ω)) := by
      symm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
    rw [e]
    calc ∑ ω, ∑ i ∈ I, ∑ j ∈ J, B i j * (clip (X i ω) * clip (Y j ω))
        ≤ ∑ _ω : Fin n → Bool, 64 * D := Finset.sum_le_sum fun ω _ => T1 ω
      _ = 64 * D * N := by simp [hN]; ring
  -- combine
  have hsplit : ∀ i j, ∑ ω, X i ω * Y j ω =
      ∑ ω, clip (X i ω) * clip (Y j ω) + (1/4) * ∑ ω, (4 * tl (X i ω)) * Y j ω +
      (1/4) * ∑ ω, clip (X i ω) * (4 * tl (Y j ω)) := by
    intro i j
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    unfold tl; ring
  have hmain : ∑ i ∈ I, ∑ j ∈ J, B i j * (∑ k, a i k * c j k) =
      (∑ i ∈ I, ∑ j ∈ J, B i j * (∑ ω, clip (X i ω) * clip (Y j ω)) +
       (1/4) * ∑ i ∈ I, ∑ j ∈ J, B i j * (∑ ω, (4 * tl (X i ω)) * Y j ω) +
       (1/4) * ∑ i ∈ I, ∑ j ∈ J, B i j * (∑ ω, clip (X i ω) * (4 * tl (Y j ω)))) / N := by
    have hij : ∀ i j, B i j * (∑ k, a i k * c j k) =
        (B i j * (∑ ω, clip (X i ω) * clip (Y j ω)) +
          (1/4) * (B i j * (∑ ω, (4 * tl (X i ω)) * Y j ω)) +
          (1/4) * (B i j * (∑ ω, clip (X i ω) * (4 * tl (Y j ω))))) / N := by
      intro i j; rw [hinner, hsplit]; ring
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hij i j]
    have hsumF : ∑ i ∈ I, ∑ j ∈ J, (B i j * (∑ ω, clip (X i ω) * clip (Y j ω)) +
          (1/4) * (B i j * (∑ ω, (4 * tl (X i ω)) * Y j ω)) +
          (1/4) * (B i j * (∑ ω, clip (X i ω) * (4 * tl (Y j ω))))) =
        ∑ i ∈ I, ∑ j ∈ J, B i j * (∑ ω, clip (X i ω) * clip (Y j ω)) +
        (1/4) * ∑ i ∈ I, ∑ j ∈ J, B i j * (∑ ω, (4 * tl (X i ω)) * Y j ω) +
        (1/4) * ∑ i ∈ I, ∑ j ∈ J, B i j * (∑ ω, clip (X i ω) * (4 * tl (Y j ω))) := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum]
    rw [← hsumF, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div]
  rw [hmain, div_le_iff₀ hNpos]
  nlinarith

lemma GP_iter (m : ℕ) : GP B I J D (128 + (I.card : ℝ) * J.card / 2 ^ m) := by
  induction m with
  | zero =>
    exact (GP_base B I J D hD).mono B I J D hD (by simp)
  | succ m ih =>
    have := GP_step B I J D hD _ ih
    convert this using 1
    rw [pow_succ]; ring

/-- Grothendieck-type rounding with constant `128`. -/
theorem groth (n : ℕ) (a : α → Fin n → ℝ) (c : β → Fin n → ℝ)
    (ha : ∀ i ∈ I, ∑ k, a i k ^ 2 ≤ 1) (hc : ∀ j ∈ J, ∑ k, c j k ^ 2 ≤ 1) :
    ∑ i ∈ I, ∑ j ∈ J, B i j * (∑ k, a i k * c j k) ≤ 128 * D := by
  set S := ∑ i ∈ I, ∑ j ∈ J, B i j * (∑ k, a i k * c j k)
  have hD0 := D_nonneg B I J D hD
  by_contra hlt
  push_neg at hlt
  have hgap : 0 < S - 128 * D := by linarith
  have hC : 0 ≤ (I.card : ℝ) * J.card := by positivity
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show 0 < (S - 128 * D) / ((I.card : ℝ) * J.card * D + 1)
    by positivity) (show (1/2 : ℝ) < 1 by norm_num)
  have := GP_iter B I J D hD m n a c ha hc
  have h2 : (I.card : ℝ) * J.card / 2 ^ m * D < S - 128 * D := by
    have hpos : 0 < (I.card : ℝ) * J.card * D + 1 := by positivity
    rw [lt_div_iff₀ hpos] at hm
    have : (I.card : ℝ) * J.card / 2 ^ m * D = (1/2) ^ m * ((I.card : ℝ) * J.card * D) := by
      rw [one_div_pow]; ring
    rw [this]
    nlinarith [show (0:ℝ) ≤ (1/2) ^ m by positivity]
  nlinarith

end boot

end Erdos1088
