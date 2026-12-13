module

public import CriticalCollapse.Proofs.Abel.MarchaudHolder
public import CriticalCollapse.Proofs.Abel.AbelInversion

/-!
# GT-CT-AB3 (partial): the interior derivative formula `F′ = 𝔐₁[f′]`

Source: §2.4, GT-CT-AB3, L.450–454
(`F = f(0) + τ^½ I[f′]`; AB1 applied to `h = f′`). Reuses `abelInverse`, `abelI`,
`abelPsi`, `marchaudRHS` of `CriticalCollapse.Proofs.Abel`. This file proves the formula
`F′(τ) = 𝔐₁[f′](τ)` for `τ ∈ (0,ℓ]` only; the vertex value and the `C^(1,β)` estimate of
the node are not proved here.
-/

@[expose] public section

namespace CriticalCollapse
namespace Centre

open Real Set MeasureTheory intervalIntegral Abel

/-- `𝔐₁[q](τ) := ½∫₀¹ q(τx)k(x)dx + q(τ) + ½∫₀¹ (q(τ) − q(τx))(1−x)^(−3/2) dx`,
`k(x) = (1−x)^(−½)`. -/
noncomputable def abelM1 (q : ℝ → ℝ) (τ : ℝ) : ℝ :=
  (1 / 2) * (∫ x in (0 : ℝ)..1, q (τ * x) * (1 - x) ^ (-(1 / 2 : ℝ))) + q τ +
    (1 / 2) * (∫ x in (0 : ℝ)..1, (q τ - q (τ * x)) * (1 - x) ^ (-(3 / 2 : ℝ)))

/-- Helper: the substitution `σ = τx` in the Marchaud integral. -/
theorem marchaud_subst (q : ℝ → ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ∫ σ in (0 : ℝ)..τ, (q τ - q σ) * (τ - σ) ^ (-(3 / 2 : ℝ)) =
      τ ^ (-(1 / 2 : ℝ)) *
        ∫ x in (0 : ℝ)..1, (q τ - q (τ * x)) * (1 - x) ^ (-(3 / 2 : ℝ)) := by
  have h1 := intervalIntegral.integral_comp_mul_left
    (fun σ => (q τ - q σ) * (τ - σ) ^ (-(3 / 2 : ℝ))) (a := 0) (b := 1) hτ.ne'
  simp only [mul_zero, mul_one, smul_eq_mul] at h1
  have h2 : ∫ x in (0 : ℝ)..1, (q τ - q (τ * x)) * (τ - τ * x) ^ (-(3 / 2 : ℝ)) =
      τ ^ (-(3 / 2 : ℝ)) *
        ∫ x in (0 : ℝ)..1, (q τ - q (τ * x)) * (1 - x) ^ (-(3 / 2 : ℝ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun x hx => ?_)
    rw [uIcc_of_le zero_le_one] at hx
    rw [show τ - τ * x = τ * (1 - x) by ring, Real.mul_rpow hτ.le (by linarith [hx.2])]
    ring
  rw [h2] at h1
  have h3 : τ ^ (-(1 / 2 : ℝ)) = τ * τ ^ (-(3 / 2 : ℝ)) := by
    conv_rhs => arg 1; rw [← Real.rpow_one τ]
    rw [← Real.rpow_add hτ]; norm_num
  rw [h3, mul_assoc, h1, ← mul_assoc, mul_inv_cancel₀ hτ.ne', one_mul]

/-- Graph node GT-CT-AB3, interior formula (partial): for
`α > ½`, `f ∈ C¹([0,ℓ])` with `f′ ∈ C^(0,α)([0,ℓ])` and `F = 𝔄⁻¹f` (`abelInverse`, (★)),
`F` is differentiable within `(0,ℓ]` at every `τ ∈ (0,ℓ]` with `F′(τ) = 𝔐₁[f′](τ)`. -/
theorem gtCtAb3_formula {α ℓ : ℝ} (hα : 1 / 2 < α) {f : ℝ → ℝ}
    (hH : ∃ C, ∀ x ∈ Icc 0 ℓ, ∀ y ∈ Icc 0 ℓ,
      |derivWithin f (Icc 0 ℓ) x - derivWithin f (Icc 0 ℓ) y| ≤ C * |x - y| ^ α) :
    ∀ τ ∈ Ioc 0 ℓ, HasDerivWithinAt (abelInverse ℓ f)
      (abelM1 (derivWithin f (Icc 0 ℓ)) τ) (Ioc 0 ℓ) τ := by
  intro τ hτ
  set q := derivWithin f (Icc 0 ℓ) with hq
  obtain ⟨-, -, hd, -⟩ := gtCtAb1_marchaud hα hH
  have hs : HasDerivWithinAt (fun t : ℝ => t ^ (1 / 2 : ℝ))
      ((1 / 2 : ℝ) * τ ^ ((1 / 2 : ℝ) - 1)) (Ioc 0 ℓ) τ :=
    (Real.hasDerivAt_rpow_const (Or.inl hτ.1.ne')).hasDerivWithinAt
  have hprod := (hs.mul (hd τ hτ)).const_add (f 0)
  have hEq : ∀ t ∈ Ioc 0 ℓ, abelInverse ℓ f t = f 0 + t ^ (1 / 2 : ℝ) * abelI q t :=
    fun t ht => abelInverse_eq ⟨ht.1.le, ht.2⟩
  refine (hprod.congr hEq (hEq τ hτ)).congr_deriv ?_
  have hab : τ ^ (1 / 2 : ℝ) * τ ^ (-(1 / 2 : ℝ)) = 1 := rpow_half_mul_rpow_neg_half hτ.1
  rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num, abelI_eq_psi q hτ.1, marchaudRHS,
    marchaud_subst q hτ.1, abelM1]
  simp only [abelPsi]
  linear_combination
    ((1 / 2) * (∫ x in (0 : ℝ)..1, q (τ * x) * (1 - x) ^ (-(1 / 2 : ℝ))) + q τ +
      (1 / 2) * (∫ x in (0 : ℝ)..1, (q τ - q (τ * x)) * (1 - x) ^ (-(3 / 2 : ℝ)))) * hab

end Centre
end CriticalCollapse
