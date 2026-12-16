import Erdos938.Main

/-!
# The `abc` corollary: `A(X) ≪_ε X^ε`

Assuming `abc` (as the hypothesis `ABC` from `Statement.lean`), every consecutive progression
with `g = gcd(m, d)` satisfies `g ≪ m^{8ρ}`, `b₀b₁b₂ ≪ m^{20ρ}` and `k² ≤ g`. In each dyadic
block the spacing lemma then leaves `≪ m^{O(ρ)}` progressions.
-/

namespace Erdos938

open Finset Real Classical

/-! ### The radical -/

lemma rad_pos (n : ℕ) : 0 < rad n :=
  prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos

lemma rad_le {n : ℕ} (hn : 0 < n) : rad n ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)

lemma rad_le_of_primeFactors_subset {a b : ℕ} (h : a.primeFactors ⊆ b.primeFactors) :
    rad a ≤ rad b :=
  prod_le_prod_of_subset_of_one_le' h fun p hp _ => (Nat.prime_of_mem_primeFactors hp).one_lt.le

lemma rad_mul_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : rad (a * b) ≤ rad a * rad b := by
  unfold rad
  rw [Nat.primeFactors_mul ha.ne' hb.ne', ← prod_union_inter]
  apply Nat.le_mul_of_pos_right
  exact prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (mem_inter.1 hp).1).pos

lemma rad_pow (n : ℕ) {k : ℕ} (hk : k ≠ 0) : rad (n ^ k) = rad n := by
  unfold rad; rw [Nat.primeFactors_pow _ hk]

lemma rad_dvd_le {a b : ℕ} (hb : 0 < b) (h : a ∣ b) : rad a ≤ rad b :=
  rad_le_of_primeFactors_subset (Nat.primeFactors_mono h hb.ne')

/-- `rad(N)² ≤ N · rad(G)` when every prime dividing `N` exactly once divides `G`. -/
theorem rad_sq_le {N G : ℕ} (hN : 0 < N) (hG : 0 < G)
    (h : ∀ p, p.Prime → p ∣ N → N.factorization p = 1 → p ∣ G) : rad N ^ 2 ≤ N * rad G := by
  set S := N.primeFactors
  have e1 : rad N ^ 2 = ∏ p ∈ S, p ^ 2 := by unfold rad; rw [prod_pow]
  have e2 : N = ∏ p ∈ S, p ^ N.factorization p := Nat.prod_primeFactors_pow_factorization hN.ne'
  set f : ℕ → ℕ := fun p => if N.factorization p = 1 then p else 1
  have h1 : ∏ p ∈ S, p ^ 2 ≤ ∏ p ∈ S, (p ^ N.factorization p * f p) := by
    apply prod_le_prod' ; intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hv : 1 ≤ N.factorization p :=
      (Nat.Prime.dvd_iff_one_le_factorization hp' hN.ne').1 (Nat.dvd_of_mem_primeFactors hp)
    simp only [f]
    split_ifs with h1
    · rw [h1]; ring_nf; exact le_rfl
    · rw [mul_one]; exact Nat.pow_le_pow_right hp'.pos (by omega)
  have h2 : ∏ p ∈ S, f p ≤ rad G := by
    simp only [f]
    rw [prod_ite, prod_const_one, mul_one]
    apply prod_le_prod_of_subset_of_one_le'
    · intro p hp
      simp only [mem_filter] at hp
      have hp' := Nat.prime_of_mem_primeFactors hp.1
      exact Nat.mem_primeFactors.2 ⟨hp', h p hp' (Nat.dvd_of_mem_primeFactors hp.1) hp.2, hG.ne'⟩
    · intro p hp _; exact (Nat.prime_of_mem_primeFactors hp).one_lt.le
  rw [prod_mul_distrib] at h1
  rw [e1]
  calc ∏ p ∈ S, p ^ 2 ≤ (∏ p ∈ S, p ^ N.factorization p) * ∏ p ∈ S, f p := h1
    _ ≤ N * rad G := by rw [← e2]; exact Nat.mul_le_mul_left _ h2

lemma Powerful.rad_sq_le {g : ℕ} (h : Powerful g) : rad g ^ 2 ≤ g := by
  have := Erdos938.rad_sq_le h.pos one_pos (fun p hp hd h1 => by
    have := h.two_le_fact hp hd; omega)
  simpa [rad] using this

/-- `rad(a²b³) ≤ ab`. -/
lemma rad_rep_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : rad (a ^ 2 * b ^ 3) ≤ a * b := by
  have : (a ^ 2 * b ^ 3).primeFactors = (a * b).primeFactors := by
    rw [Nat.primeFactors_mul (by positivity) (by positivity), Nat.primeFactors_pow _ (by norm_num),
      Nat.primeFactors_pow _ (by norm_num), Nat.primeFactors_mul ha.ne' hb.ne']
  unfold rad; rw [this]
  exact rad_le (Nat.mul_pos ha hb)

/-! ### Arithmetic of one progression -/

/-- Integer facts for the `abc` argument. With `g = gcd(m,d)`, `H = m/g`, `D = d/g`,
`u = H - D`, `v = H + D`. -/
theorem abc_facts {x d : ℕ} (h : ConsecAP x d) :
    let m := x + d; let g := Nat.gcd m d; let H := m / g; let D := d / g
    0 < g ∧ 0 < D ∧ D < H ∧ g * H = m ∧
    (H - D) * (H + D) + D ^ 2 = H ^ 2 ∧ Nat.Coprime ((H - D) * (H + D)) (D ^ 2) ∧
    0 < (H - D) * (H + D) ∧
    rad ((H - D) * (H + D) * D ^ 2 * H ^ 2) ≤ rad ((H - D) * (H + D) * H) * D ∧
    rad ((H - D) * (H + D) * H) ^ 4 ≤ H ^ 6 * g ∧
    rad ((H - D) * (H + D) * H) ≤ ra x * rb x * (ra (x + d) * rb (x + d)) *
      (ra (x + 2 * d) * rb (x + 2 * d)) ∧
    (ra x * rb x * (ra (x + d) * rb (x + d)) * (ra (x + 2 * d) * rb (x + 2 * d))) ^ 2 *
      (rb x * rb (x + d) * rb (x + 2 * d)) ≤ 8 * (g * H) ^ 3 ∧
    g * D ^ 2 ≤ 9 * H ∧ content x d ^ 2 ≤ g := by
  intro m g H D
  have hm : m = x + d := rfl
  have hd := h.d_pos
  have hx := h.x_pos
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hd
  have hgm : g ∣ m := Nat.gcd_dvd_left m d
  have hgd : g ∣ d := Nat.gcd_dvd_right m d
  have eH : g * H = m := Nat.mul_div_cancel' hgm
  have eD : g * D = d := Nat.mul_div_cancel' hgd
  have hD : 0 < D := Nat.pos_of_ne_zero (by rintro h0; rw [h0] at eD; omega)
  have hDH : D < H := by
    by_contra hc; push Not at hc
    have : g * H ≤ g * D := Nat.mul_le_mul_left _ hc
    omega
  have hcop : Nat.Coprime H D := Nat.coprime_div_gcd_div_gcd hg
  set u := H - D
  set v := H + D
  have hu : 0 < u := by omega
  have ex : x = g * u := by simp only [u]; rw [Nat.mul_sub, eH, eD]; omega
  have ey : x + 2 * d = g * v := by simp only [v]; rw [mul_add, eH, eD, hm]; ring
  have em : x + d = g * H := eH.symm
  have huv : u * v + D ^ 2 = H ^ 2 := by
    simp only [u, v]
    have : D ≤ H := hDH.le
    zify [this]; ring
  have hcop2 : Nat.Coprime (u * v) (D ^ 2) := by
    apply Nat.Coprime.pow_right
    apply Nat.Coprime.mul_left
    · exact (Nat.coprime_sub_self_left hDH.le).2 hcop
    · exact Nat.coprime_add_self_left.2 hcop
  have huv0 : 0 < u * v := Nat.mul_pos hu (by omega)
  have hH : 0 < H := by omega
  -- (c)
  have hc : rad (u * v * D ^ 2 * H ^ 2) ≤ rad (u * v * H) * D := by
    have hdv : u * v * D ^ 2 * H ^ 2 ∣ (u * v * H * D) ^ 2 := ⟨u * v, by ring⟩
    calc rad (u * v * D ^ 2 * H ^ 2) ≤ rad ((u * v * H * D) ^ 2) := rad_dvd_le (by positivity) hdv
      _ = rad (u * v * H * D) := rad_pow _ (by norm_num)
      _ ≤ rad (u * v * H) * rad D := rad_mul_le (by positivity) hD
      _ ≤ rad (u * v * H) * D := Nat.mul_le_mul_left _ (rad_le hD)
  -- (d)
  have hgp : Powerful g := by
    have : g = Nat.gcd x (x + d) := by
      show Nat.gcd (x + d) d = Nat.gcd x (x + d)
      rw [Nat.gcd_add_self_left, Nat.gcd_self_add_right]
    rw [this]; exact h.p0.gcd h.p1
  have hd1 : rad (u * v * H) ^ 2 ≤ u * v * H * rad g := by
    apply rad_sq_le (by positivity) hg
    intro p hp hdiv h1
    by_contra hpg
    have hcp : Nat.Coprime (p ^ 2) g := Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hpg)
    have key : ∀ w, p ∣ w → Powerful (g * w) → p ^ 2 ∣ w := by
      intro w hw hpw
      exact hcp.dvd_of_dvd_mul_left (hpw.sq_dvd hp (Dvd.dvd.mul_left hw g))
    have h2 : p ^ 2 ∣ u * v * H := by
      rcases (Nat.Prime.dvd_mul hp).1 hdiv with h3 | h3
      · rcases (Nat.Prime.dvd_mul hp).1 h3 with h4 | h4
        · exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (key u h4 (ex ▸ h.p0)) _) _
        · exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (key v h4 (ey ▸ h.p2)) _) _
      · exact Dvd.dvd.mul_left (key H h3 (em ▸ h.p1)) _
    have := (hp.pow_dvd_iff_le_factorization (by positivity)).1 h2
    omega
  have hd2 : u * v * H ≤ H ^ 3 := by
    have : u * v ≤ H ^ 2 := by omega
    calc u * v * H ≤ H ^ 2 * H := Nat.mul_le_mul_right _ this
      _ = H ^ 3 := by ring
  have hd : rad (u * v * H) ^ 4 ≤ H ^ 6 * g := by
    have hrg := hgp.rad_sq_le
    calc rad (u * v * H) ^ 4 = (rad (u * v * H) ^ 2) ^ 2 := by ring
      _ ≤ (u * v * H * rad g) ^ 2 := Nat.pow_le_pow_left hd1 2
      _ = (u * v * H) ^ 2 * rad g ^ 2 := by ring
      _ ≤ (H ^ 3) ^ 2 * g := Nat.mul_le_mul (Nat.pow_le_pow_left hd2 2) hrg
      _ = H ^ 6 * g := by ring
  -- (e)
  have e0 := rep_eq' h.p0; have e1 := rep_eq' h.p1; have e2 := rep_eq' h.p2
  have he : rad (u * v * H) ≤ ra x * rb x * (ra (x + d) * rb (x + d)) *
      (ra (x + 2 * d) * rb (x + 2 * d)) := by
    have hdvd : u * v * H ∣ x * (x + d) * (x + 2 * d) := by
      rw [em, ey, ex]; exact ⟨g ^ 3, by ring⟩
    have hpos : 0 < x * (x + d) * (x + 2 * d) := by positivity
    calc rad (u * v * H) ≤ rad (x * (x + d) * (x + 2 * d)) := rad_dvd_le hpos hdvd
      _ ≤ rad (x * (x + d)) * rad (x + 2 * d) := rad_mul_le (by positivity) (by omega)
      _ ≤ rad x * rad (x + d) * rad (x + 2 * d) :=
          Nat.mul_le_mul_right _ (rad_mul_le hx (by omega))
      _ ≤ _ := by
          apply Nat.mul_le_mul (Nat.mul_le_mul _ _) _
          · conv_lhs => rw [e0]
            exact rad_rep_le (ra_pos _) (rb_pos _)
          · conv_lhs => rw [e1]
            exact rad_rep_le (ra_pos _) (rb_pos _)
          · conv_lhs => rw [e2]
            exact rad_rep_le (ra_pos _) (rb_pos _)
  have hP : (ra x * rb x * (ra (x + d) * rb (x + d)) * (ra (x + 2 * d) * rb (x + 2 * d))) ^ 2 *
      (rb x * rb (x + d) * rb (x + 2 * d)) ≤ 8 * (g * H) ^ 3 := by
    have : (ra x * rb x * (ra (x + d) * rb (x + d)) * (ra (x + 2 * d) * rb (x + 2 * d))) ^ 2 *
        (rb x * rb (x + d) * rb (x + 2 * d)) = (ra x ^ 2 * rb x ^ 3) * (ra (x + d) ^ 2 * rb (x + d) ^ 3) *
          (ra (x + 2 * d) ^ 2 * rb (x + 2 * d) ^ 3) := by ring
    rw [this, ← e0, ← e1, ← e2, ← em]
    have h1 : x ≤ 2 * (x + d) := by omega
    have h2 : x + d ≤ 2 * (x + d) := by omega
    have h3 : x + 2 * d ≤ 2 * (x + d) := by omega
    calc x * (x + d) * (x + 2 * d) ≤ (2 * (x + d)) * (2 * (x + d)) * (2 * (x + d)) :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
      _ = 8 * (x + d) ^ 3 := by ring
  -- (f)
  have hf : g * D ^ 2 ≤ 9 * H := by
    obtain ⟨s, h1, h2, h3⟩ := h.step_bound
    have hd2 : d ^ 2 ≤ 9 * m := by
      have : d * d ≤ (2 * s + 1) * (2 * s + 1) := Nat.mul_le_mul h3 h3
      have : s ≤ s * s := Nat.le_mul_self s
      nlinarith
    have : g * (g * D ^ 2) ≤ g * (9 * H) := by
      calc g * (g * D ^ 2) = (g * D) ^ 2 := by ring
        _ = d ^ 2 := by rw [eD]
        _ ≤ 9 * m := hd2
        _ = g * (9 * H) := by rw [← eH]; ring
    exact Nat.le_of_mul_le_mul_left this hg
  -- (g)
  have hk : content x d ^ 2 ≤ g := by
    obtain ⟨h1, h2⟩ := content_sq_dvd h
    exact Nat.le_of_dvd hg (Nat.dvd_gcd (Nat.dvd_add h1 h2) h2)
  exact ⟨hg, hD, hDH, eH, huv, hcop2, huv0, hc, hd, he, hP, hf, hk⟩

/-! ### Applying `abc` -/

lemma abc_K_pos {ρ K : ℝ}
    (hK : ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) ^ (1 - ρ) ≤ K * (rad (a * b * c) : ℝ)) : 0 < K := by
  have := hK 1 1 2 one_pos one_pos rfl (by norm_num)
  have h1 : (0 : ℝ) < (2 : ℕ) ^ (1 - ρ) := by positivity
  have h2 : (0 : ℝ) < (rad (1 * 1 * 2) : ℝ) := by exact_mod_cast rad_pos _
  by_contra hc; push Not at hc
  have : K * (rad (1 * 1 * 2) : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc h2.le
  linarith

/-- Under `abc`: `k² ≤ 81K⁴ m^{8ρ}` and `b₀b₁b₂ ≤ 72K²(81K⁴)² m^{20ρ}`. -/
theorem abc_triple {ρ K : ℝ} (hρ : 0 < ρ)
    (hK : ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) ^ (1 - ρ) ≤ K * (rad (a * b * c) : ℝ)) {x d : ℕ} (h : ConsecAP x d) :
    (content x d : ℝ) ^ 2 ≤ 81 * K ^ 4 * (((x + d : ℕ) : ℝ) ^ ρ) ^ 8 ∧
    ((rb x * rb (x + d) * rb (x + 2 * d) : ℕ) : ℝ) ≤
      72 * K ^ 2 * (81 * K ^ 4) ^ 2 * (((x + d : ℕ) : ℝ) ^ ρ) ^ 20 := by
  have hK0 := abc_K_pos hK
  obtain ⟨hg, hD, hDH, eH, huv, hcop, huv0, hc, hd, he, hP, hf, hk⟩ := abc_facts h
  set m := x + d
  set g := Nat.gcd m d
  set H := m / g
  set D := d / g
  set R1 := rad ((H - D) * (H + D) * H)
  set P := ra x * rb x * (ra (x + d) * rb (x + d)) * (ra (x + 2 * d) * rb (x + 2 * d))
  set B := rb x * rb (x + d) * rb (x + 2 * d)
  have habc := hK _ _ _ huv0 (by positivity) huv hcop
  have hH : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  set w : ℝ := (H : ℝ) ^ (1 - ρ)
  set y : ℝ := (H : ℝ) ^ ρ
  have hw : 0 < w := by positivity
  have hy : 0 < y := by positivity
  have hwy : w * y = H := by
    simp only [w, y]; rw [← rpow_add hH]; norm_num
  have hl : ((H ^ 2 : ℕ) : ℝ) ^ (1 - ρ) = w ^ 2 := by
    push_cast
    rw [← rpow_natCast, ← rpow_mul hH.le, mul_comm, rpow_mul hH.le]; simp [w]
  rw [hl] at habc
  have hcR : ((rad ((H - D) * (H + D) * D ^ 2 * H ^ 2) : ℕ) : ℝ) ≤ (R1 : ℝ) * D := by
    exact_mod_cast hc
  have hA : w ^ 2 ≤ K * R1 * D := by
    calc w ^ 2 ≤ K * (rad ((H - D) * (H + D) * D ^ 2 * H ^ 2) : ℝ) := habc
      _ ≤ K * ((R1 : ℝ) * D) := mul_le_mul_of_nonneg_left hcR hK0.le
      _ = K * R1 * D := by ring
  have hR1 : (0 : ℝ) ≤ R1 := by positivity
  have hDr : (0 : ℝ) ≤ D := by positivity
  have hdR : (R1 : ℝ) ^ 4 ≤ (H : ℝ) ^ 6 * g := by exact_mod_cast hd
  have hfR : (g : ℝ) * D ^ 2 ≤ 9 * H := by exact_mod_cast hf
  have hgr : (0 : ℝ) < g := by exact_mod_cast hg
  -- (I)  g ≤ 81 K⁴ y⁸
  have hI : (g : ℝ) ≤ 81 * K ^ 4 * y ^ 8 := by
    have h1 : w ^ 8 ≤ (K * R1 * D) ^ 4 := by
      have := pow_le_pow_left₀ (by positivity) hA 4
      rw [← pow_mul] at this; exact this
    have h2 : (K * R1 * D) ^ 4 ≤ K ^ 4 * ((H : ℝ) ^ 6 * g) * D ^ 4 := by
      rw [mul_pow, mul_pow]
      apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdR (by positivity)) (by positivity)
    have h3 : (g : ℝ) * w ^ 8 ≤ 81 * K ^ 4 * (H : ℝ) ^ 8 := by
      have := mul_le_mul_of_nonneg_left (h1.trans h2) hgr.le
      have h4 : ((g : ℝ) * D ^ 2) ^ 2 ≤ (9 * H) ^ 2 := pow_le_pow_left₀ (by positivity) hfR 2
      calc (g : ℝ) * w ^ 8 ≤ g * (K ^ 4 * ((H : ℝ) ^ 6 * g) * D ^ 4) := this
        _ = K ^ 4 * (H : ℝ) ^ 6 * ((g : ℝ) * D ^ 2) ^ 2 := by ring
        _ ≤ K ^ 4 * (H : ℝ) ^ 6 * (9 * H) ^ 2 :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = 81 * K ^ 4 * (H : ℝ) ^ 8 := by ring
    rw [← hwy] at h3
    have : (g : ℝ) * w ^ 8 ≤ (81 * K ^ 4 * y ^ 8) * w ^ 8 := by
      calc (g : ℝ) * w ^ 8 ≤ 81 * K ^ 4 * (w * y) ^ 8 := h3
        _ = (81 * K ^ 4 * y ^ 8) * w ^ 8 := by ring
    exact le_of_mul_le_mul_right this (by positivity)
  -- (II) B ≤ 72 K² g² y⁴
  have heR : (R1 : ℝ) ≤ P := by exact_mod_cast he
  have hPR : (P : ℝ) ^ 2 * B ≤ 8 * ((g : ℝ) * H) ^ 3 := by exact_mod_cast hP
  have hB0 : (0 : ℝ) ≤ B := by positivity
  have hII : (B : ℝ) ≤ 72 * K ^ 2 * (g : ℝ) ^ 2 * y ^ 4 := by
    have h1 : w ^ 4 ≤ (K * R1 * D) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hA 2
      rw [← pow_mul] at this; exact this
    have h2 : (K * R1 * D) ^ 2 ≤ K ^ 2 * (P : ℝ) ^ 2 * D ^ 2 := by
      rw [mul_pow, mul_pow]
      apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hR1 heR 2) (by positivity)) (by positivity)
    have h3 : (B : ℝ) * g * w ^ 4 ≤ 72 * K ^ 2 * (g : ℝ) ^ 3 * (H : ℝ) ^ 4 := by
      calc (B : ℝ) * g * w ^ 4 ≤ B * g * (K ^ 2 * (P : ℝ) ^ 2 * D ^ 2) :=
            mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
        _ = K ^ 2 * ((P : ℝ) ^ 2 * B) * ((g : ℝ) * D ^ 2) := by ring
        _ ≤ K ^ 2 * (8 * ((g : ℝ) * H) ^ 3) * (9 * H) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left hPR (by positivity)) hfR (by positivity)
              (by positivity)
        _ = 72 * K ^ 2 * (g : ℝ) ^ 3 * (H : ℝ) ^ 4 := by ring
    rw [← hwy] at h3
    have : (B : ℝ) * (g * w ^ 4) ≤ (72 * K ^ 2 * (g : ℝ) ^ 2 * y ^ 4) * (g * w ^ 4) := by
      calc (B : ℝ) * (g * w ^ 4) = B * g * w ^ 4 := by ring
        _ ≤ 72 * K ^ 2 * (g : ℝ) ^ 3 * (w * y) ^ 4 := h3
        _ = _ := by ring
    exact le_of_mul_le_mul_right this (by positivity)
  -- y ≤ m^ρ
  have hHm : (H : ℝ) ≤ ((x + d : ℕ) : ℝ) := by
    have : H ≤ m := Nat.div_le_self _ _
    exact_mod_cast this
  have hyY : y ≤ ((x + d : ℕ) : ℝ) ^ ρ := rpow_le_rpow hH.le hHm hρ.le
  set Y := ((x + d : ℕ) : ℝ) ^ ρ
  have hy8 : y ^ 8 ≤ Y ^ 8 := pow_le_pow_left₀ hy.le hyY 8
  have hgY : (g : ℝ) ≤ 81 * K ^ 4 * Y ^ 8 :=
    hI.trans (mul_le_mul_of_nonneg_left hy8 (by positivity))
  have hkR : (content x d : ℝ) ^ 2 ≤ g := by exact_mod_cast hk
  refine ⟨hkR.trans hgY, ?_⟩
  calc (B : ℝ) ≤ 72 * K ^ 2 * (g : ℝ) ^ 2 * y ^ 4 := hII
    _ ≤ 72 * K ^ 2 * (81 * K ^ 4 * Y ^ 8) ^ 2 * Y ^ 4 := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hgr.le hgY 2)
          (by positivity)) (pow_le_pow_left₀ hy.le hyY 4) (by positivity) (by positivity)
    _ = 72 * K ^ 2 * (81 * K ^ 4) ^ 2 * Y ^ 20 := by ring

/-! ### Counting -/

/-- Consecutive progressions with `M ≤ m < 2M` and `m ≤ X`. -/
noncomputable def ablk (X M : ℕ) : Finset (ℕ × ℕ) :=
  (range (2 * M) ×ˢ range (2 * M)).filter
    (fun p => ConsecAP p.1 p.2 ∧ M ≤ p.1 + p.2 ∧ p.1 + p.2 < 2 * M ∧ p.1 + p.2 ≤ X)

lemma mem_ablk {X M : ℕ} {p : ℕ × ℕ} :
    p ∈ ablk X M ↔ ConsecAP p.1 p.2 ∧ M ≤ p.1 + p.2 ∧ p.1 + p.2 < 2 * M ∧ p.1 + p.2 ≤ X := by
  unfold ablk
  simp only [mem_filter, mem_product, mem_range]
  constructor
  · intro h; exact h.2
  · intro h; exact ⟨⟨by omega, by omega⟩, h⟩

theorem card_ablk {ρ K : ℝ} (hρ : 0 < ρ)
    (hK : ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) ^ (1 - ρ) ≤ K * (rad (a * b * c) : ℝ)) {X M : ℕ} (hX : 1 ≤ X) (hM : 1 ≤ M) :
    ((ablk X M).card : ℝ) ≤
      (5184 + 504 * K ^ 2 * (72 * K ^ 2 * (81 * K ^ 4) ^ 2) ^ 2) * ((X : ℝ) ^ ρ) ^ 44 := by
  have hK0 := abc_K_pos hK
  set Yx : ℝ := (X : ℝ) ^ ρ
  have hY1 : 1 ≤ Yx := one_le_rpow (by exact_mod_cast hX) hρ.le
  have hY44 : 1 ≤ Yx ^ 44 := one_le_pow₀ hY1
  set C1 := 504 * K ^ 2 * (72 * K ^ 2 * (81 * K ^ 4) ^ 2) ^ 2
  have hC1 : 0 ≤ C1 := by positivity
  rcases lt_or_ge M 36 with hsmall | hlarge
  · have hsub : ablk X M ⊆ range (2 * M) ×ˢ range (2 * M) := filter_subset _ _
    have h1 := card_le_card hsub
    rw [card_product, card_range] at h1
    have h2 : (2 * M) * (2 * M) ≤ 72 * 72 := Nat.mul_le_mul (by omega) (by omega)
    have : ((ablk X M).card : ℝ) ≤ 5184 := by
      have := h1.trans h2; exact_mod_cast this
    nlinarith
  set V : ℝ := 72 * K ^ 2 * (81 * K ^ 4) ^ 2 * Yx ^ 20
  set Kc : ℕ := ⌊9 * K ^ 2 * Yx ^ 4⌋₊
  set Trip := (Icc 1 (4 * M) ×ˢ Icc 1 (4 * M) ×ˢ Icc 1 (4 * M)).filter
      (fun q : ℕ × ℕ × ℕ => ((q.1 * q.2.1 * q.2.2 : ℕ) : ℝ) ≤ V)
  have h1 : (ablk X M).card ≤ ((Trip ×ˢ Icc 1 Kc) ×ˢ range 7).card := by
    apply card_le_card_of_injOn
      (fun p => (((rb p.1, rb (p.1 + p.2), rb (p.1 + 2 * p.2)), content p.1 p.2), bucket M p.1 p.2))
    · intro p hp
      have hb := mem_ablk.1 hp
      obtain ⟨hk1, hb1⟩ := abc_triple hρ hK hb.1
      have hmX : (((p.1 + p.2 : ℕ) : ℝ)) ^ ρ ≤ Yx :=
        rpow_le_rpow (by positivity) (by exact_mod_cast hb.2.2.2) hρ.le
      have hm0 : (0 : ℝ) ≤ ((p.1 + p.2 : ℕ) : ℝ) ^ ρ := by positivity
      have hlt : p.1 + 2 * p.2 < 4 * M := by omega
      simp only [Trip, coe_product, coe_filter, coe_range, coe_Icc, Set.mem_prod, Set.mem_ofPred_eq,
        mem_product, mem_Icc, Set.mem_Iio, Set.mem_Icc]
      refine ⟨⟨⟨⟨⟨rb_pos _, ?_⟩, ⟨rb_pos _, ?_⟩, ⟨rb_pos _, ?_⟩⟩, ?_⟩, ⟨content_pos _ _, ?_⟩⟩, ?_⟩
      · linarith [rb_le_tm (n := p.1) hb.1.p0]
      · linarith [rb_le_tm hb.1.p1]
      · linarith [rb_le_tm hb.1.p2]
      · refine hb1.trans ?_
        apply mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm0 hmX 20) (by positivity)
      · apply Nat.le_floor
        have h8 : (content p.1 p.2 : ℝ) ^ 2 ≤ (9 * K ^ 2 * Yx ^ 4) ^ 2 := by
          refine hk1.trans ?_
          have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm0 hmX 8)
            (by positivity : (0 : ℝ) ≤ 81 * K ^ 4)
          calc _ ≤ 81 * K ^ 4 * Yx ^ 8 := this
            _ = (9 * K ^ 2 * Yx ^ 4) ^ 2 := by ring
        exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h8
      · exact bucket_lt hb.1 hb.2.1
    · intro p hp q hq hpq
      simp only [Prod.mk.injEq] at hpq
      obtain ⟨⟨⟨e0, e1, e2⟩, ek⟩, ej⟩ := hpq
      have bp := mem_ablk.1 hp
      have bq := mem_ablk.1 hq
      obtain ⟨h1, h2⟩ := spacing hlarge bp.1 bq.1 bp.2.1 bp.2.2.1 bq.2.1 bq.2.2.1 e0 e1 e2 ek ej
      exact Prod.ext h1 h2
  have h2 := card_triple_le (s := 2) (by norm_num) (by norm_num) (4 * M) (V := V) (by positivity)
  have hZ : Z 2 = 2 := by unfold Z; norm_num
  rw [hZ, rpow_two] at h2
  have hKc : (Kc : ℝ) ≤ 9 * K ^ 2 * Yx ^ 4 := Nat.floor_le (by positivity)
  calc ((ablk X M).card : ℝ) ≤ (((Trip ×ˢ Icc 1 Kc) ×ˢ range 7).card : ℝ) := by exact_mod_cast h1
    _ = (Trip.card : ℝ) * Kc * 7 := by
        rw [card_product, card_product, card_range]; simp
    _ ≤ (V ^ 2 * 2 ^ 3) * (9 * K ^ 2 * Yx ^ 4) * 7 := by
        apply mul_le_mul_of_nonneg_right (mul_le_mul h2 hKc (by positivity) (by positivity))
          (by norm_num)
    _ = C1 * Yx ^ 44 := by simp only [V, C1]; ring
    _ ≤ (5184 + C1) * Yx ^ 44 := by nlinarith

/-- **Proposition (abc).** -/
theorem abc_bound : ABCBoundStatement := by
  intro hABC ε hε
  set ρ := ε / 45
  have hρ : 0 < ρ := by positivity
  obtain ⟨K, hK⟩ := hABC ρ hρ
  set C0 := 5184 + 504 * K ^ 2 * (72 * K ^ 2 * (81 * K ^ 4) ^ 2) ^ 2
  have hC0 : 0 ≤ C0 := by positivity
  set L := 1 / (ρ * Real.log 2) + 1
  have hL : 0 ≤ L := by have := Real.log_pos (by norm_num : (1:ℝ) < 2); positivity
  refine ⟨L * C0, fun X => ?_⟩
  rcases Nat.eq_zero_or_pos X with rfl | hX
  · rw [A_eq]
    have : ((range (0 + 1) ×ˢ range (0 + 1)).filter
        (fun p : ℕ × ℕ => ConsecAP p.1 p.2 ∧ p.1 + 2 * p.2 ≤ 0)) = ∅ := by
      rw [filter_eq_empty_iff]; intro p _ hp; have := hp.1.d_pos; omega
    rw [this]; simp; positivity
  set J := Nat.log 2 X
  have hsub : (range (X + 1) ×ˢ range (X + 1)).filter
      (fun p => ConsecAP p.1 p.2 ∧ p.1 + 2 * p.2 ≤ X) ⊆
      (range (J + 1)).biUnion (fun j => ablk X (2 ^ j)) := by
    intro p hp
    simp only [mem_filter] at hp
    obtain ⟨-, hc, hle⟩ := hp
    have hm1 : 1 ≤ p.1 + p.2 := by have := hc.d_pos; omega
    have hlo := Nat.pow_log_le_self 2 (show p.1 + p.2 ≠ 0 by omega)
    have hhi := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (p.1 + p.2)
    have hJ : Nat.log 2 (p.1 + p.2) ≤ J := Nat.log_mono_right (by omega)
    rw [pow_succ] at hhi
    rw [mem_biUnion]
    refine ⟨Nat.log 2 (p.1 + p.2), ?_, ?_⟩
    · rw [mem_range]; omega
    · rw [mem_ablk]
      exact ⟨hc, hlo, by omega, by omega⟩
  have h1 := (card_le_card hsub).trans card_biUnion_le
  set Yx : ℝ := (X : ℝ) ^ ρ
  have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have h2 : (∑ j ∈ range (J + 1), (ablk X (2 ^ j)).card : ℝ) ≤ (J + 1) * (C0 * Yx ^ 44) := by
    have : ∀ j ∈ range (J + 1), ((ablk X (2 ^ j)).card : ℝ) ≤ C0 * Yx ^ 44 :=
      fun j _ => card_ablk hρ hK hX Nat.one_le_two_pow
    calc _ ≤ ∑ j ∈ range (J + 1), C0 * Yx ^ 44 := sum_le_sum this
      _ = (J + 1) * (C0 * Yx ^ 44) := by simp
  have hJr : ((J : ℝ) + 1) ≤ L * Yx := by
    have h2J : (2 : ℝ) ^ J ≤ X := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hlog2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
    have hJlog : (J : ℝ) * Real.log 2 ≤ Real.log X := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h2J
    have hlogX : Real.log X ≤ Yx / ρ := Real.log_le_rpow_div (by positivity) hρ
    have hY1 : 1 ≤ Yx := one_le_rpow hXr hρ.le
    have hJ' : (J : ℝ) ≤ Yx / (ρ * Real.log 2) := by
      rw [le_div_iff₀ (by positivity)]
      calc (J : ℝ) * (ρ * Real.log 2) = ρ * ((J : ℝ) * Real.log 2) := by ring
        _ ≤ ρ * (Yx / ρ) := mul_le_mul_of_nonneg_left (hJlog.trans hlogX) hρ.le
        _ = Yx := by field_simp
    simp only [L]
    calc (J : ℝ) + 1 ≤ Yx / (ρ * Real.log 2) + Yx := by linarith
      _ = (1 / (ρ * Real.log 2) + 1) * Yx := by ring
  have hY45 : Yx * Yx ^ 44 = (X : ℝ) ^ ε := by
    simp only [Yx]
    rw [← pow_succ', ← rpow_natCast, ← rpow_mul (by positivity)]
    congr 1; simp only [ρ]; push_cast; ring
  calc (A X : ℝ) ≤ (∑ j ∈ range (J + 1), (ablk X (2 ^ j)).card : ℝ) := by
        rw [A_eq]; exact_mod_cast h1
    _ ≤ (J + 1) * (C0 * Yx ^ 44) := h2
    _ ≤ (L * Yx) * (C0 * Yx ^ 44) := mul_le_mul_of_nonneg_right hJr (by positivity)
    _ = L * C0 * (Yx * Yx ^ 44) := by ring
    _ = L * C0 * (X : ℝ) ^ ε := by rw [hY45]

end Erdos938
