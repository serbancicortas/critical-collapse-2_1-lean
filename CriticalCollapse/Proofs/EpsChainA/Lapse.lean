module

public import CriticalCollapse.Proofs.Eps290.RaychaudhuriChange

@[expose] public section
namespace CriticalCollapse.EpsChainA
open Set
open scoped ContDiff

/-- Graph node P:non-collapsing-data-on-uepsilon-definition#lapse-ode-interior
(source L2311–2317). The positive lapse itself is the unique smooth solution
of the prescribed logarithmic equation, including its one-sided vertex jet. -/
theorem nonCollapsingDataOnUEpsilonDefinition_lapseOdeInterior
    {a : ℝ} (ha : a < 0) (eps : ℝ) {r phi : ℝ → ℝ}
    (hr : ContDiffOn ℝ ∞ r (Ico a 0)) (hphi : ContDiffOn ℝ ∞ phi (Ico a 0))
    (hrv : ∀ v ∈ Ico a 0, 0 < derivWithin r (Ico a 0) v) :
    ∃ Omega : ℝ → ℝ, ContDiffOn ℝ ∞ Omega (Ico a 0) ∧
      (∀ v ∈ Ico a 0, 0 < Omega v) ∧ Omega a = 1 ∧
      (∀ v ∈ Ico a 0, HasDerivWithinAt (fun t => Real.log ((Omega t)^2))
        ((derivWithin (derivWithin r (Ico a 0)) (Ico a 0) v +
          r v * ((1 - eps) * derivWithin phi (Ico a 0) v)^2) / derivWithin r (Ico a 0) v)
            (Ico a 0) v) ∧
      (∀ other : ℝ → ℝ, (∀ v ∈ Ico a 0, 0 < other v) → other a = 1 →
        (∀ v ∈ Ico a 0, HasDerivWithinAt (fun t => Real.log ((other t)^2))
          ((derivWithin (derivWithin r (Ico a 0)) (Ico a 0) v +
            r v * ((1 - eps) * derivWithin phi (Ico a 0) v)^2) / derivWithin r (Ico a 0) v)
              (Ico a 0) v) → EqOn other Omega (Ico a 0)) :=
  Eps290.lapseOdeInterior_positiveLapse ha
    (Eps290.interiorLapseCoefficient_regular ha eps hr hphi hrv)

/-- Graph node P:non-collapsing-data-on-uepsilon-definition#lapse-ode-exterior
(source L2322–2328). The matching value is exactly the chart Jacobian times
the squared interior lapse; the unique positive exterior lapse is C3. -/
theorem nonCollapsingDataOnUEpsilonDefinition_lapseOdeExterior
    {n : ℕ} (hn : 1 ≤ n) {VC V0 omegaC : ℝ}
    (hVC : VC < 0) (hV0 : 0 < V0) (homegaC : 0 < omegaC) (eps : ℝ)
    {r phi : ℝ → ℝ} (hr : ContDiffOn ℝ 4 r (Icc VC V0))
    (hphi : ContDiffOn ℝ 3 phi (Icc VC V0))
    (hrv : ∀ V ∈ Icc VC V0, 0 < derivWithin r (Icc VC V0) V) :
    ∃ Omega : ℝ → ℝ, ContDiffOn ℝ 3 Omega (Icc VC V0) ∧
      (∀ V ∈ Icc VC V0, 0 < Omega V) ∧
      (Omega VC)^2 = 2 * (n : ℝ) * |VC|^((2*n-1 : ℕ) : ℝ) * omegaC^2 ∧
      (∀ V ∈ Icc VC V0, HasDerivWithinAt (fun t => Real.log ((Omega t)^2))
        ((derivWithin (derivWithin r (Icc VC V0)) (Icc VC V0) V +
          r V * ((1 - eps) * derivWithin phi (Icc VC V0) V)^2) / derivWithin r (Icc VC V0) V)
            (Icc VC V0) V) ∧
      (∀ other : ℝ → ℝ, (∀ V ∈ Icc VC V0, 0 < other V) →
        (other VC)^2 = 2 * (n : ℝ) * |VC|^((2*n-1 : ℕ) : ℝ) * omegaC^2 →
        (∀ V ∈ Icc VC V0, HasDerivWithinAt (fun t => Real.log ((other t)^2))
          ((derivWithin (derivWithin r (Icc VC V0)) (Icc VC V0) V +
            r V * ((1 - eps) * derivWithin phi (Icc VC V0) V)^2) / derivWithin r (Icc VC V0) V)
              (Icc VC V0) V) → EqOn other Omega (Icc VC V0)) := by
  have hJ : 0 < 2 * (n : ℝ) * |VC|^((2*n-1 : ℕ) : ℝ) := by
    rw [← GammaCe.outgoingJacobian_sourceFormula n hVC]
    exact GammaCe.outgoingJacobian_pos hn hVC
  exact Eps290.lapseOdeExterior_positiveLapse (hVC.trans hV0)
    (mul_pos hJ (sq_pos_of_pos homegaC))
    (Eps290.exteriorLapseCoefficient_regular (hVC.trans hV0) eps hr hphi hrv)

/-- Graph node P:non-collapsing-data-on-uepsilon-definition#overlap-consistency
(source L2326). Both prescribed logarithmic ODEs and the exact matching
value imply agreement throughout the overlap in the two outgoing charts. -/
theorem nonCollapsingDataOnUEpsilonDefinition_overlapConsistency
    {n : ℕ} (hn : 1 ≤ n) {a VC V0 eps : ℝ} (hVC : VC < 0) (hV0 : 0 ≤ V0)
    (hstart : a ≤ GammaCe.inverseOutgoingChart n VC)
    {r phi rBar phiBar f g : ℝ → ℝ}
    (hr : ContDiffOn ℝ 2 r (Ico a 0)) (hphi : ContDiffOn ℝ 1 phi (Ico a 0))
    (hrBar : ContDiffOn ℝ 2 rBar (Icc VC V0)) (hphiBar : ContDiffOn ℝ 1 phiBar (Icc VC V0))
    (hrmatch : ∀ V ∈ Ico VC 0, rBar V = r (GammaCe.inverseOutgoingChart n V))
    (hphimatch : ∀ V ∈ Ico VC 0, phiBar V = phi (GammaCe.inverseOutgoingChart n V))
    (hrv : ∀ v ∈ Ico a 0, 0 < derivWithin r (Ico a 0) v)
    (hf : ∀ v ∈ Ico a 0, 0 < f v) (hg : ∀ V ∈ Icc VC V0, 0 < g V)
    (hfd : ∀ v ∈ Ico a 0, HasDerivWithinAt (fun t => Real.log (f t))
      (Eps290.interiorLapseCoefficient a eps r phi v) (Ico a 0) v)
    (hgd : ∀ V ∈ Icc VC V0, HasDerivWithinAt (fun t => Real.log (g t))
      (Eps290.exteriorLapseCoefficient VC V0 eps rBar phiBar V) (Icc VC V0) V)
    (hbase : g VC = GammaCe.outgoingJacobian n VC * f (GammaCe.inverseOutgoingChart n VC)) :
    ∀ V ∈ Ico VC 0, g V = 2 * (n : ℝ) * |V|^((2*n-1 : ℕ) : ℝ) *
      f (GammaCe.inverseOutgoingChart n V) :=
  Eps290.nonCollapsingDataOnUEpsilonDefinition_overlapConsistency hn hVC hV0 hstart
    hr hphi hrBar hphiBar hrmatch hphimatch hrv hf hg hfd hgd hbase

end CriticalCollapse.EpsChainA
