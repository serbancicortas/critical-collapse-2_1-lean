module

public import CriticalCollapse.Proofs.Core239.Constants

@[expose] public section
namespace CriticalCollapse.Core239
open Set Loc4 GtCt14 CentreExt DoubleNull SmallSet2.Unique

/-- Graph nodes GT-CT-CORE and CTX-VC, solution clauses
: the landed classical centre
solution class supplies the frozen C² double-null solution carrier,
including both Raychaudhuri equations on the closed triangle. -/
theorem classUJ_isDoubleNullSolution {Λ t₀ δ : ℝ} {F : ℝ → ℝ}
    (hΛ : Λ < 0) (hδ : 0 < δ) {X : Triple} (hX : X ∈ classUJ Λ F t₀ δ) :
    IsDoubleNullSolution 2 Λ (centreTriangle t₀ (t₀ + δ))
      (fun q => Real.exp (toNullField X.2.1 q)) (toNullField X.1) (toNullField X.2.2) := by
  let D := centreTriangle t₀ (t₀ + δ)
  let Ω := fun q => Real.exp (toNullField X.2.1 q)
  let r := toNullField X.1
  let φ := toNullField X.2.2
  have hw := gtCt14_waveSystem hΛ hδ hX
  have hc := (gtCt14_constraints hΛ hδ hX).1
  refine ⟨le_rfl, hw.uniqueDiffOn, hw.contDiffOn_Ω2, hw.contDiffOn_r,
    hw.contDiffOn_φ, hw.Ω2_pos, ?_⟩
  intro p hp
  obtain ⟨h1, h2, h3⟩ := hw.wave p hp
  have hu := hw.uniqueDiffOn p hp
  have dΩ := hw.contDiffOn_Ω2.differentiableOn two_ne_zero p hp
  have hne : Ω p ≠ 0 := (hw.Ω2_pos p hp).ne'
  have di := dΩ.inv hne
  change DifferentiableWithinAt ℝ (fun q => (Ω q)⁻¹) D p at di
  have hi := ((hasFDerivAt_inv hne).comp_hasFDerivWithinAt p dΩ.hasFDerivWithinAt).fderivWithin hu
  change fderivWithin ℝ (fun q => (Ω q)⁻¹) D p =
    (ContinuousLinearMap.toSpanSingleton ℝ (-(Ω p ^ 2)⁻¹)).comp (fderivWithin ℝ Ω D p) at hi
  have hiU : partialU D (fun q => (Ω q)⁻¹) p = -(Ω p ^ 2)⁻¹ * partialU D Ω p := by
    simp only [partialU, hi, ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul]
    ring
  have hiV : partialV D (fun q => (Ω q)⁻¹) p = -(Ω p ^ 2)⁻¹ * partialV D Ω p := by
    simp only [partialV, hi, ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul]
    ring
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · change partialU D (fun q => (Ω q)⁻¹ * partialU D r q) p =
      -((Ω p)⁻¹ * r p * partialU D φ p ^ 2)
    rw [partialU_mul hu di (differentiableWithinAt_partialU
      (hw.contDiffOn_r.of_le (by norm_num)) hw.uniqueDiffOn hp), hiU]
    have he := (hc p hp).1
    change GT03.constraintU D Ω r φ p = 0 at he
    unfold GT03.constraintU at he
    rw [GT03.partialU_log hu dΩ hne] at he
    change _ = -((Ω p)⁻¹ * r p * partialU D φ p ^ 2)
    field_simp
    field_simp at he
    nlinarith [he]
  · change partialV D (fun q => (Ω q)⁻¹ * partialV D r q) p =
      -((Ω p)⁻¹ * r p * partialV D φ p ^ 2)
    rw [partialV_mul hu di (differentiableWithinAt_partialV
      (hw.contDiffOn_r.of_le (by norm_num)) hw.uniqueDiffOn hp), hiV]
    have he := (hc p hp).2
    change GT03.constraintV D Ω r φ p = 0 at he
    unfold GT03.constraintV at he
    rw [GT03.partialV_log hu dΩ hne] at he
    change _ = -((Ω p)⁻¹ * r p * partialV D φ p ^ 2)
    field_simp
    field_simp at he
    nlinarith [he]

end CriticalCollapse.Core239
