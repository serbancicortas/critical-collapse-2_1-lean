module

public import Mathlib

@[expose] public section

namespace CriticalCollapse.BnChainE

open Set

/-- Graph node BNASM-EQR: the conditional
equal-radius conversion, on the actual paired radial image. All radial
derivatives are within their closed radial domains. The background interval
contains both paired radii, hence their entire segment. The cone and all
constants are fixed before the admissible perturbation parameter is chosen. -/
theorem bnasmEqr
    {J Iε : Set ℝ} {r rε f fε : ℝ → ℝ} {a b A B M ε : ℝ} {σ : ℕ}
    (hab : a < b) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hσ : σ = 0 ∨ σ = 1)
    (hf : ContDiffOn ℝ 3 f (Icc a b))
    (hpaired : ∀ x ∈ J, ∀ j : ℕ, 1 ≤ j → j ≤ 2 →
      |iteratedDerivWithin j fε Iε (rε x) -
        (1-ε)^σ * iteratedDerivWithin j f (Icc a b) (r x)| ≤ A*ε)
    (hr : ∀ x ∈ J, |rε x-r x| ≤ B*ε)
    (hmargin : ∀ x ∈ J, r x ∈ Icc a b ∧ rε x ∈ Icc a b)
    (hbound : ∀ k : ℕ, k ≤ 3 → ∀ ρ ∈ Icc a b,
      |iteratedDerivWithin k f (Icc a b) ρ| ≤ M) :
    ∀ ρ ∈ rε '' J, ∀ j : ℕ, 1 ≤ j → j ≤ 2 →
      |iteratedDerivWithin j fε Iε ρ - iteratedDerivWithin j f (Icc a b) ρ| ≤
        (A+M*B+M)*ε := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hbound 0 (by omega) a ⟨le_rfl, hab.le⟩)
  have hs : |(1-ε)^σ| ≤ 1 := by
    rcases hσ with rfl | rfl <;> simp only [pow_zero, pow_one]
    · norm_num
    · rw [abs_of_nonneg (by linarith)]
      linarith
  have hs1 : |(1-ε)^σ-1| ≤ ε := by
    rcases hσ with rfl | rfl <;> simp only [pow_zero, pow_one]
    · simpa using hε
    · have heq : 1-ε-1 = -ε := by ring
      rw [heq, abs_neg, abs_of_nonneg hε]
  rintro ρ ⟨x, hx, rfl⟩ j hj hj2
  have hd := hf.differentiableOn_iteratedDerivWithin
    (m := j) (by exact_mod_cast (show j < 3 by omega)) (uniqueDiffOn_Icc hab)
  have hshift : |iteratedDerivWithin j f (Icc a b) (r x) -
      iteratedDerivWithin j f (Icc a b) (rε x)| ≤ M*(B*ε) := by
    have he := (convex_Icc a b).norm_image_sub_le_of_norm_derivWithin_le hd
      (fun t ht => by
        simpa only [← iteratedDerivWithin_succ, Real.norm_eq_abs] using
          hbound (j+1) (by omega) t ht)
      (hmargin x hx).2 (hmargin x hx).1
    simp only [Real.norm_eq_abs] at he
    exact he.trans (mul_le_mul_of_nonneg_left
      (by simpa only [abs_sub_comm] using hr x hx) hM)
  let q := (1-ε)^σ
  let u := iteratedDerivWithin j fε Iε (rε x)
  let v := iteratedDerivWithin j f (Icc a b) (r x)
  let w := iteratedDerivWithin j f (Icc a b) (rε x)
  have hfirst : |u-q*v| ≤ A*ε := hpaired x hx j hj hj2
  have hsecond : |q*(v-w)| ≤ M*(B*ε) := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hs (abs_nonneg _)).trans (by simpa using hshift)
  have hthird : |(q-1)*w| ≤ ε*M := by
    rw [abs_mul]
    exact mul_le_mul hs1 (hbound j (by omega) _ (hmargin x hx).2) (abs_nonneg _) hε
  have heq : u-w = (u-q*v)+q*(v-w)+(q-1)*w := by ring
  change |u-w| ≤ _
  rw [heq]
  calc
    _ ≤ |u-q*v|+|q*(v-w)|+|(q-1)*w| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ A*ε+M*(B*ε)+ε*M := add_le_add (add_le_add hfirst hsecond) hthird
    _ = (A+M*B+M)*ε := by ring

/-- Graph node BNASM-EQR0 (review L.88–96):
the scalar order-zero estimate uses the first derivative on the whole
centre-starting interval. Closed endpoints use within-domain derivatives. -/
theorem bnasmEqr0
    {fε f : ℝ → ℝ} {R a₀ C₁ ε : ℝ}
    (hR : 0 ≤ R) (hε : 0 ≤ ε)
    (hfε : ContDiffOn ℝ 1 fε (Icc 0 R)) (hf : ContDiffOn ℝ 1 f (Icc 0 R))
    (hcentreε : fε 0 = (1-ε)*a₀) (hcentre : f 0 = a₀)
    (hd : ∀ ρ ∈ Icc 0 R,
      |derivWithin fε (Icc 0 R) ρ-derivWithin f (Icc 0 R) ρ| ≤ C₁*ε) :
    ∀ ρ ∈ Icc 0 R, |fε ρ-f ρ| ≤ ε*(|a₀|+R*C₁) := by
  have hC : 0 ≤ C₁*ε := (abs_nonneg _).trans (hd 0 ⟨le_rfl, hR⟩)
  intro ρ hρ
  have he := (convex_Icc (0 : ℝ) R).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => ((hfε.differentiableOn one_ne_zero t ht).hasDerivWithinAt.sub
      (hf.differentiableOn one_ne_zero t ht).hasDerivWithinAt))
    (fun t ht => by simpa only [Real.norm_eq_abs] using hd t ht)
    (show (0 : ℝ) ∈ Icc 0 R from ⟨le_rfl, hR⟩) hρ
  simp only [Real.norm_eq_abs, sub_zero] at he
  have hc : |fε 0-f 0| = ε*|a₀| := by
    rw [hcentreε, hcentre, show (1-ε)*a₀-a₀ = -ε*a₀ by ring,
      abs_mul, abs_neg, abs_of_nonneg hε]
  calc
    |fε ρ-f ρ| ≤ |(fε ρ-f ρ)-(fε 0-f 0)|+|fε 0-f 0| := by
      have h := abs_add_le ((fε ρ-f ρ)-(fε 0-f 0)) (fε 0-f 0)
      simpa only [sub_add_cancel] using h
    _ ≤ (C₁*ε)*|ρ|+ε*|a₀| := add_le_add he hc.le
    _ ≤ (C₁*ε)*R+ε*|a₀| := add_le_add
      (mul_le_mul_of_nonneg_left
        (show |ρ| ≤ R by simpa only [abs_of_nonneg hρ.1] using hρ.2) hC) le_rfl
    _ = ε*(|a₀|+R*C₁) := by ring

end CriticalCollapse.BnChainE
