module

public import CriticalCollapse.Proofs.Gt36.BondiFields
public import CriticalCollapse.Proofs.Ident.DvLogGamma

@[expose] public section
namespace CriticalCollapse.P66ExtA
open Set

/-- Graph node EXT-B3 (EXTE-CLOSE §4; corrected C3):
the three outgoing transport equations for the pullbacks of gamma,
gammabar and N = n phi follow from the frozen double-null equations.
The coefficient 2r in the scalar equation follows directly from the wave
clause. No additional transport equation is assumed. -/
theorem bondiPullback_equations {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hΛ : Λ ≤ 0) {p : ℝ × ℝ} (hp : p ∈ D)
    (hpi : p ∈ closure (interior D)) (hr : 0 < r p)
    (hv : 0 < partialV D r p) :
    partialV D (Gt36.bondiGamma D Ω r) p =
      Gt36.bondiGamma D Ω r p * r p * (partialV D φ p)^2 / partialV D r p ∧
    partialV D (Gt36.bondiGammabar D r) p =
      |Λ| * r p * Gt36.bondiGamma D Ω r p * partialV D r p ∧
    partialV D (partialU D φ) p =
      (Gt36.bondiGammabar D r p * (partialV D φ p / partialV D r p) / 2 -
        partialU D φ p) / (2 * r p) * partialV D r p := by
  have hD := hsol.2.1
  have hΩ := hsol.2.2.1
  have hr4 := hsol.2.2.2.1
  have hφ := hsol.2.2.2.2.1
  have hpos := hsol.2.2.2.2.2.1 p hp
  have hsol2 : IsDoubleNullSolution 2 Λ D Ω r φ :=
    ⟨by norm_num, hD, hΩ.of_le (by norm_num), hr4.of_le (by norm_num),
      hφ.of_le (by norm_num), hsol.2.2.2.2.2⟩
  have hdγ : DifferentiableWithinAt ℝ (Gt36.bondiGamma D Ω r) D p := by
    change DifferentiableWithinAt ℝ (Ω * (partialV D r)⁻¹) D p
    exact
      (hΩ.differentiableOn (by norm_num) p hp).mul
        (((Calc.contDiffOn_partialV hD hr4).differentiableOn (by norm_num) p hp).inv hv.ne')
  have hlog := (Ident.w2DvLogGamma hsol2 hp hv.ne' hr.le).1
  have hγpos : 0 < Gt36.bondiGamma D Ω r p := div_pos hpos hv
  have hlog' := GT03.partialV_log (hD p hp) hdγ hγpos.ne'
  change partialV D (fun q => Real.log (Gt36.bondiGamma D Ω r q)) p = _ at hlog
  have hγeq : partialV D (Gt36.bondiGamma D Ω r) p =
      Gt36.bondiGamma D Ω r p * r p * (partialV D φ p)^2 / partialV D r p := by
    rw [hlog'] at hlog
    field_simp [hγpos.ne', hv.ne'] at hlog ⊢
    nlinarith [hlog]
  have hru : DifferentiableWithinAt ℝ (partialU D r) D p :=
    (Calc.contDiffOn_partialU hD hr4).differentiableOn (by norm_num) p hp
  have hconst : partialV D (fun q => -2 * partialU D r q) p =
      -2 * partialV D (partialU D r) p := by
    have he := ((hasFDerivWithinAt_const (-2) p D).mul hru.hasFDerivWithinAt).fderivWithin (hD p hp)
    exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0,1)) he |>.trans (by simp [partialV])
  have hcommR := (DoubleNull.partialU_partialV_comm (hr4.of_le (by norm_num)) hD hp hpi).symm
  have hcommφ := (DoubleNull.partialU_partialV_comm (hφ.of_le (by norm_num)) hD hp hpi).symm
  have hEq := hsol.2.2.2.2.2.2 p hp
  refine ⟨hγeq, ?_, ?_⟩
  · change partialV D (fun q => -2 * partialU D r q) p = _
    rw [hconst, hcommR, abs_of_nonpos hΛ]
    unfold Gt36.bondiGamma
    field_simp [hv.ne']
    nlinarith [hEq.2.1]
  · rw [hcommφ]
    unfold Gt36.bondiGammabar
    field_simp [hr.ne', hv.ne']
    nlinarith [hEq.1]

end CriticalCollapse.P66ExtA
