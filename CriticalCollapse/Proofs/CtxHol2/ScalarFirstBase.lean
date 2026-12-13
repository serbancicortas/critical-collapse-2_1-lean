module

public import CriticalCollapse.Proofs.CtxHol.ScalarFromBase
public import CriticalCollapse.Proofs.CtxHol.RectangleHolder

@[expose] public section

namespace CriticalCollapse.CtxHol

open Set MeasureTheory intervalIntegral

/-- The top-order-free parameter mask used in the first scalar equation:
positions 3,5,6 are unused by its coefficients. -/
noncomputable def firstScalarMask (x : ScalarJet) : ScalarJet :=
  fun i => if i=3 ∨ i=5 ∨ i=6 then 0 else x i

/-- Graph node CTX-HOL: resetting unused
low-order jet positions to zero preserves the compact parameter box. -/
theorem ctxHol_firstScalarMask_mem {r₀ k : ℝ} (hk : 0 ≤ k) {x : ScalarJet}
    (h : x ∈ scalarJetBox r₀ k) : firstScalarMask x ∈ scalarJetBox r₀ k := by
  have hb := (pi_norm_le_iff_of_nonneg hk).mp (mem_closedBall_zero_iff.mp h.1)
  refine ⟨mem_closedBall_zero_iff.mpr ((pi_norm_le_iff_of_nonneg hk).mpr ?_),?_⟩
  · intro i
    dsimp only [firstScalarMask]
    split_ifs
    · simpa only [norm_zero] using hk
    · exact hb i
  · change r₀ ≤ firstScalarMask x 0
    change r₀ ≤ x 0
    exact h.2

/-- The low-order parameters for transporting phi_u: positions occupied by
phi_u and the second radius derivatives are set to zero.
Their transverse derivatives require no pure second scalar derivative. -/
noncomputable def firstScalarJetU (Q : Set (ℝ × ℝ)) (r φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ScalarJet :=
  firstScalarMask (scalarJetU Q r φ p)

/-- Graph node CTX-HOL: the actual first-order
parameters lie in the same uniform low-order parameter box. -/
theorem ctxHol_firstScalarJetU_mem {r₀ k : ℝ} {Q : Set (ℝ × ℝ)} {r φ : ℝ × ℝ → ℝ}
    {p : ℝ × ℝ} (hk : 0 ≤ k) (h : scalarJetU Q r φ p ∈ scalarJetBox r₀ k) :
    firstScalarJetU Q r φ p ∈ scalarJetBox r₀ k :=
  ctxHol_firstScalarMask_mem hk h

/-- Graph node CTX-HOL: the first-order scalar
forcing is affine in the transported unknown, with low-order parameters only. -/
theorem ctxHol_scalar_first_affine (Q : Set (ℝ × ℝ)) (r φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    phiForcing Q r φ p =
      (scalarFirstCoefficients (firstScalarJetU Q r φ p)).1 * partialU Q φ p +
      (scalarFirstCoefficients (firstScalarJetU Q r φ p)).2 := by
  simp [phiForcing,scalarFirstCoefficients,firstScalarJetU,firstScalarMask,scalarJetU,div_eq_mul_inv]
  ring

/-- Graph node CTX-HOL: the parameter derivatives
in the transverse direction use only low-order radius derivatives and the mixed
scalar forcing, so no top-order scalar sup is required at level one. -/
theorem ctxHol_firstScalarJetU_derivative {Λ u₀ u₁ v₀ v₁ : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 2 Λ (Icc u₀ u₁ ×ˢ Icc v₀ v₁) Ω2 r φ)
    (hr : ∀ p ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁, 0 < r p)
    {p : ℝ × ℝ} (hp : p ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁) :
    let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
    HasDerivWithinAt (fun u => firstScalarJetU Q r φ (u,p.2))
      ![partialU Q r p,partialU Q (partialU Q r) p,partialU Q (partialV Q r) p,
        0,phiForcing Q r φ p,0,0] (Icc u₀ u₁) p.1 := by
  dsimp only
  let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
  have hQ := hsol.2.1
  have hr2 : ContDiffOn ℝ 2 r Q := hsol.2.2.2.1.of_le (by norm_num)
  have hdr := Calc.hasDerivWithinAt_slice_partialU hp.2 (hr2.differentiableOn (by norm_num) p hp)
  have hdru := Calc.hasDerivWithinAt_slice_partialU hp.2
    ((Calc.contDiffOn_partialU hQ (n := 1) hr2).differentiableOn one_ne_zero p hp)
  have hdrv := Calc.hasDerivWithinAt_slice_partialU hp.2
    ((Calc.contDiffOn_partialV hQ (n := 1) hr2).differentiableOn one_ne_zero p hp)
  have hdpv := Calc.hasDerivWithinAt_slice_partialU hp.2
    ((Calc.contDiffOn_partialV hQ (n := 1) hsol.2.2.2.2.1).differentiableOn one_ne_zero p hp)
  rw [(ctxHol_mixed_equations hsol hr).1 hp] at hdpv
  apply hasDerivWithinAt_pi.mpr
  intro i
  fin_cases i
  · simpa [firstScalarJetU,firstScalarMask,scalarJetU] using hdr
  · simpa [firstScalarJetU,firstScalarMask,scalarJetU] using hdru
  · simpa [firstScalarJetU,firstScalarMask,scalarJetU] using hdrv
  · simpa [firstScalarJetU,firstScalarMask,scalarJetU] using hasDerivWithinAt_const p.1 (Icc u₀ u₁) (0 : ℝ)
  · simpa [firstScalarJetU,firstScalarMask,scalarJetU] using hdpv
  · simpa [firstScalarJetU,firstScalarMask,scalarJetU] using hasDerivWithinAt_const p.1 (Icc u₀ u₁) (0 : ℝ)
  · simpa [firstScalarJetU,firstScalarMask,scalarJetU] using hasDerivWithinAt_const p.1 (Icc u₀ u₁) (0 : ℝ)

end CriticalCollapse.CtxHol
