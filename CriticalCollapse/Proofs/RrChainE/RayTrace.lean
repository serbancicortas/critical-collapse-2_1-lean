module

public import CriticalCollapse.Proofs.RrChainE.RayU

@[expose] public section
namespace CriticalCollapse.RrChainE
open Set DoubleNull

/-- Graph node RM61-omega (EXTE-CLOSE §6.1, Identity): Ray u
on the frozen solution carrier restricts to the exact logarithmic ODE
on any closed incoming zero-edge segment, including both endpoints. -/
theorem rm61omega_zeroEdgeDerivative {Λ a b x : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hline : ∀ y ∈ Icc a b, (y,0) ∈ D) (hx : x ∈ Icc a b)
    (hru : partialU D r (x,0) < 0) :
    HasDerivWithinAt
      (fun y => Real.log ((Ω (y,0))⁻¹ * (-partialU D r (y,0))))
      (r (x,0)*(partialU D φ (x,0))^2/(-partialU D r (x,0))) (Icc a b) x := by
  have hp := hline x hx
  have hΩp := hsol.2.2.2.2.2.1 _ hp
  have hΩ := hsol.2.2.1.differentiableOn (by norm_num) _ hp
  have hr := differentiableWithinAt_partialU
    (hsol.2.2.2.1.of_le (by norm_num)) hsol.2.1 hp
  have hN : 0 < (Ω (x,0))⁻¹ * (-partialU D r (x,0)) :=
    mul_pos (inv_pos.mpr hΩp) (neg_pos.mpr hru)
  have hf : DifferentiableWithinAt ℝ
      (fun q => Real.log ((Ω q)⁻¹ * (-partialU D r q))) D (x,0) :=
    ((hΩ.inv hΩp.ne').mul hr.neg).log hN.ne'
  have hpath : HasDerivWithinAt (fun y : ℝ => ((y,0) : ℝ × ℝ))
      (1,0) (Icc a b) x := by
    simpa using (hasDerivWithinAt_id x (Icc a b)).prodMk
      (hasDerivWithinAt_const x (Icc a b) (0 : ℝ))
  have H : HasDerivWithinAt
      (fun y => Real.log ((Ω (y,0))⁻¹ * (-partialU D r (y,0))))
      (partialU D (fun q => Real.log ((Ω q)⁻¹ * (-partialU D r q))) (x,0))
      (Icc a b) x := by
    simpa only [partialU,Function.comp_def] using
      hf.hasFDerivWithinAt.comp_hasDerivWithinAt x hpath hline
  rwa [rm61omega_rayU hsol hp hru] at H

/-- Graph node RM61-omega (EXTE-CLOSE §6.1, Integrand): the two
actual Ray-u logarithms have derivative exactly equal to the difference
of their source quotients. Both charts retain their own frozen domains. -/
theorem rm61omega_zeroEdgeDifference {Λ a b x : ℝ} {D DE : Set (ℝ × ℝ)}
    {Ω r φ ΩE rE φE : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hsolE : IsDoubleNullSolution 3 Λ DE ΩE rE φE)
    (hline : ∀ y ∈ Icc a b, (y,0) ∈ D)
    (hlineE : ∀ y ∈ Icc a b, (y,0) ∈ DE)
    (hx : x ∈ Icc a b) (hru : partialU D r (x,0) < 0)
    (hruE : partialU DE rE (x,0) < 0) :
    HasDerivWithinAt
      (fun y => Real.log ((ΩE (y,0))⁻¹ * (-partialU DE rE (y,0)))-
        Real.log ((Ω (y,0))⁻¹ * (-partialU D r (y,0))))
      (rE (x,0)*(partialU DE φE (x,0))^2/(-partialU DE rE (x,0))-
        r (x,0)*(partialU D φ (x,0))^2/(-partialU D r (x,0))) (Icc a b) x :=
  (rm61omega_zeroEdgeDerivative hsolE hlineE hx hruE).sub
    (rm61omega_zeroEdgeDerivative hsol hline hx hru)

end CriticalCollapse.RrChainE
