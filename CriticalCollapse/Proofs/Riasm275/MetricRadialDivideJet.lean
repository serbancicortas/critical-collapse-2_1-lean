module

public import CriticalCollapse.Proofs.Riasm275.MetricOrbitHessian

@[expose] public section
namespace CriticalCollapse.Riasm275.MetricBridge
open Set Filter Topology

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810): an orbit
lift is C² within its original chart domain at each off-axis point. -/
theorem orbitLift_contDiffWithinAt_off {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f D) {p : Fin 3 → ℝ} (hp : p ∈ cartesianDomain D)
    (h0 : cartesianRadius p ≠ 0) :
    ContDiffWithinAt ℝ 2 (fun q => f (cartesianOrbitPoint q)) (cartesianDomain D) p := by
  have hsq : ContDiffAt ℝ 2 (fun q : Fin 3 → ℝ => q 1^2+q 2^2) p := by fun_prop
  have hρ : ContDiffAt ℝ 2 cartesianRadius p := hsq.sqrt (by
    intro h; exact h0 (by simp [cartesianRadius,h]))
  have ht : ContDiffAt ℝ 2 (fun q : Fin 3 → ℝ => q 0) p := by fun_prop
  exact (hf _ hp).comp p ((ht.sub hρ).prodMk (ht.add hρ)).contDiffWithinAt
    (show MapsTo cartesianOrbitPoint (cartesianDomain D) D from fun _ h => h)

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810): the first
actual derivative of a radial quotient in the regular chart. -/
theorem radialDivide_first_off {E : Set (Fin 3 → ℝ)} {H : (Fin 3 → ℝ) → ℝ}
    {p : Fin 3 → ℝ} (hE : UniqueDiffWithinAt ℝ E p)
    (hH : DifferentiableWithinAt ℝ H E p) (h0 : cartesianRadius p ≠ 0) (Z : Fin 3 → ℝ) :
    fderivWithin ℝ (fun q => H q/cartesianRadius q) E p Z =
      fderivWithin ℝ H E p Z/cartesianRadius p-
        H p/cartesianRadius p^2*radialProjection p Z := by
  have hi := (hasDerivAt_inv h0).comp_hasFDerivAt p (cartesianRadius_hasFDeriv h0)
  have Hd := (hH.hasFDerivWithinAt.mul hi.hasFDerivWithinAt).fderivWithin hE
  simp only [Function.comp_def] at Hd
  change fderivWithin ℝ (fun q => H q*(cartesianRadius q)⁻¹) E p = _ at Hd
  have he : (fun q => H q/cartesianRadius q) = (fun q => H q*(cartesianRadius q)⁻¹) := by
    funext q; exact div_eq_mul_inv _ _
  rw [he,Hd]
  simp [cartesianRadialCovector,radialProjection,div_eq_mul_inv]
  ring

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810): the actual
second partial of a radial quotient has only the expected first,
second and third inverse powers of radius. -/
theorem radialDivide_second_off {E : Set (Fin 3 → ℝ)} {H : (Fin 3 → ℝ) → ℝ}
    (hE : UniqueDiffOn ℝ E) (hH : DifferentiableOn ℝ H E)
    {p : Fin 3 → ℝ} (hp : p ∈ E) (h0 : cartesianRadius p ≠ 0) (W Z : Fin 3 → ℝ)
    (hHZ : DifferentiableWithinAt ℝ (fun q => fderivWithin ℝ H E q Z) E p) :
    fderivWithin ℝ (fun q => fderivWithin ℝ (fun z => H z/cartesianRadius z) E q Z) E p W =
      fderivWithin ℝ (fun q => fderivWithin ℝ H E q Z) E p W/cartesianRadius p-
      fderivWithin ℝ H E p Z/cartesianRadius p^2*radialProjection p W-
      fderivWithin ℝ H E p W/cartesianRadius p^2*radialProjection p Z-
      H p/cartesianRadius p^3 *
        (W 1*Z 1+W 2*Z 2-3*radialProjection p W*radialProjection p Z) := by
  have hi := (hasDerivAt_inv h0).comp_hasFDerivAt p (cartesianRadius_hasFDeriv h0)
  have hn := radialProjection_hasFDeriv h0 Z
  have Hf := ((hHZ.hasFDerivWithinAt.mul hi.hasFDerivWithinAt).sub
    (((hH p hp).hasFDerivWithinAt.mul (hi.hasFDerivWithinAt.pow 2)).mul hn.hasFDerivWithinAt)).fderivWithin (hE _ hp)
  simp only [Function.comp_def,Pi.mul_apply] at Hf
  change fderivWithin ℝ (fun q => fderivWithin ℝ H E q Z*(cartesianRadius q)⁻¹-
    H q*((cartesianRadius q)⁻¹)^2*radialProjection q Z) E p = _ at Hf
  have he : (fun q => fderivWithin ℝ (fun z => H z/cartesianRadius z) E q Z) =ᶠ[𝓝[E] p]
      (fun q => fderivWithin ℝ H E q Z*(cartesianRadius q)⁻¹-
        H q*((cartesianRadius q)⁻¹)^2*radialProjection q Z) := by
    have hρc : Continuous cartesianRadius := by unfold cartesianRadius; fun_prop
    have hn0 : ∀ᶠ q in 𝓝[E] p, cartesianRadius q ≠ 0 :=
      mem_nhdsWithin_of_mem_nhds ((isOpen_ne_fun hρc continuous_const).mem_nhds h0)
    filter_upwards [self_mem_nhdsWithin,hn0] with q hq hq0
    rw [radialDivide_first_off (hE _ hq) (hH _ hq) hq0 Z]
    simp [div_eq_mul_inv]
  rw [he.fderivWithin_eq_of_mem hp,Hf]
  simp [cartesianRadialCovector,radialProjection,div_eq_mul_inv]
  ring

end CriticalCollapse.Riasm275.MetricBridge
