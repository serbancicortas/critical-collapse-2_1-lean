module

public import CriticalCollapse.Proofs.MiscBGB.SourceAlgebra
public import CriticalCollapse.Proofs.Ident.DvLogGamma
public import CriticalCollapse.Proofs.GT03.ConstraintPropagation

@[expose] public section

namespace CriticalCollapse.MiscBGB

open Set Gt36

/-- IIF-PHI source identity TQ (II-F-CLOSE L176–186): the common-chart
outgoing derivative of Q has the inverse Jacobian on every epsilon
term. Both mixed derivatives are derived from the frozen wave system. -/
theorem iifPhi_transportQ {Lambda eps mu : ℝ} {D De : Set (ℝ × ℝ)}
    {O r phi Oe re phie : ℝ × ℝ → ℝ} {p pe : ℝ × ℝ}
    (hs : IsDoubleNullSolution 2 Lambda D O r phi)
    (hse : IsDoubleNullSolution 2 Lambda De Oe re phie)
    (hp : p ∈ D) (hpe : pe ∈ De)
    (hi : p ∈ closure (interior D)) (hie : pe ∈ closure (interior De))
    (hr : r p ≠ 0) (hre : re pe ≠ 0) :
    let P := partialV De phie pe - (1 - eps) * partialV D phi p
    let Q := partialU De phie pe - (1 - eps) * partialU D phi p
    2 * (mu⁻¹ * partialV De (partialU De phie) pe -
        (1 - eps) * partialV D (partialU D phi) p) +
        (mu⁻¹ * partialV De re pe / re pe) * Q =
      -(partialU De re pe / re pe) * mu⁻¹ * P - (1 - eps) *
        ((partialU De re pe / re pe * mu⁻¹ - partialU D r p / r p) * partialV D phi p) -
      (1 - eps) * ((mu⁻¹ * partialV De re pe / re pe - partialV D r p / r p) * partialU D phi p) := by
  have hw := (hs.2.2.2.2.2.2 p hp).1
  have hwe := (hse.2.2.2.2.2.2 pe hpe).1
  have hc := DoubleNull.partialU_partialV_comm hs.2.2.2.2.1 hs.2.1 hp hi
  have hce := DoubleNull.partialU_partialV_comm hse.2.2.2.2.1 hse.2.1 hpe hie
  rw [hc] at hw
  rw [hce] at hwe
  dsimp only
  field_simp [hr, hre]
  linear_combination r p * mu⁻¹ * hwe - (1 - eps) * re pe * hw

/-- IIF-GAM source equation (arXiv v1 L.850, II-F-CLOSE L257–261):
the outgoing gamma derivative follows from the full frozen equations,
with only a point-local nonzero radial Jacobian. -/
theorem gamma_outgoing_equation {Lambda : ℝ} {D : Set (ℝ × ℝ)}
    {O r phi : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hs : IsDoubleNullSolution 2 Lambda D O r phi) (hp : p ∈ D)
    (hv : partialV D r p ≠ 0) :
    partialV D (bondiGamma D O r) p =
      bondiGamma D O r p * r p / partialV D r p * (partialV D phi p) ^ 2 := by
  have hO1 : ContDiffOn ℝ 1 O D := hs.2.2.1.of_le (by norm_num)
  have hr2 : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le (by norm_num)
  have hgd : DifferentiableWithinAt ℝ (bondiGamma D O r) D p := by
    have hOd : DifferentiableWithinAt ℝ O D p := hO1.differentiableOn one_ne_zero p hp
    have hRv : DifferentiableWithinAt ℝ (partialV D r) D p :=
      DoubleNull.differentiableWithinAt_partialV hr2 hs.2.1 hp
    have hInv : DifferentiableWithinAt ℝ (fun q => (partialV D r q)⁻¹) D p := hRv.inv hv
    have hMul : DifferentiableWithinAt ℝ (fun q => O q * (partialV D r q)⁻¹) D p := by
      fun_prop
    change DifferentiableWithinAt ℝ (fun q => O q / partialV D r q) D p
    simpa only [div_eq_mul_inv] using hMul
  have hgne : bondiGamma D O r p ≠ 0 := div_ne_zero (hs.2.2.2.2.2.1 p hp).ne' hv
  have hl := GT03.partialV_log (hs.2.1 p hp) hgd hgne
  have he := Ident.pDvLogGamma_fst hs hp hv
  change partialV D (fun q => Real.log (bondiGamma D O r q)) p = _ at he
  rw [hl] at he
  field_simp [hv, hgne] at he ⊢
  nlinarith only [he]

/-- IIF-GAM equation (5.1) (II-F-CLOSE L257–266): the actual
own-chart gamma derivative difference has the stated three scalar
terms. The full wave/Raychaudhuri systems supply the derivatives;
the algebraic identity alone is not assumed as a node premise. -/
theorem iifGam_waveIdentity {Lambda eps : ℝ} {D De : Set (ℝ × ℝ)}
    {O r phi Oe re phie : ℝ × ℝ → ℝ} {p pe : ℝ × ℝ}
    (hs : IsDoubleNullSolution 2 Lambda D O r phi)
    (hse : IsDoubleNullSolution 2 Lambda De Oe re phie)
    (hp : p ∈ D) (hpe : pe ∈ De)
    (hr : r p ≠ 0) (hv : 0 < partialV D r p) (hve : 0 < partialV De re pe) :
    let P := partialV De phie pe - (1 - eps) * partialV D phi p
    let kappa := (1 + (bondiGamma De Oe re pe / bondiGamma D O r p - 1)) *
      (1 + (re pe - r p) / r p) *
      Real.exp (-(Real.log (partialV De re pe) - Real.log (partialV D r p))) - 1
    let W := bondiGamma D O r p * r p / partialV D r p
    partialV De (bondiGamma De Oe re) pe - partialV D (bondiGamma D O r) p =
      W * (((1 + kappa) * (1 - eps) ^ 2 - 1) * (partialV D phi p) ^ 2 +
        (1 + kappa) * (2 * (1 - eps) * P * partialV D phi p + P ^ 2)) := by
  rw [gamma_outgoing_equation hse hpe hve.ne', gamma_outgoing_equation hs hp hv.ne']
  exact iifGam_factorization (div_ne_zero (hs.2.2.2.2.2.1 p hp).ne' hv.ne') hr hv hve

end CriticalCollapse.MiscBGB
