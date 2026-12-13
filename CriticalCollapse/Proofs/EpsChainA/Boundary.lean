module

public import CriticalCollapse.Proofs.Eps290.ConeGamma

@[expose] public section
namespace CriticalCollapse.EpsChainA
open Set
open scoped ContDiff

/-- Graph node P:region-i-epsilon-proposition#difference-with-gar-on-c-eps
(source L2308–2317, L2509–2512). Construct the prescribed perturbed lapse
from the smooth characteristic data and prove all three Garfinkle boundary
identities. No perturbed spacetime solution or boundary estimate is assumed. -/
theorem regionIEpsilonProposition_differenceWithGarOnCEps
    {a eps c : ℝ} (ha : a < 0) {r phi OmegaSq : ℝ → ℝ}
    (hr : ContDiffOn ℝ ∞ r (Ico a 0))
    (hphi : ContDiffOn ℝ ∞ phi (Ico a 0))
    (hOmega : ∀ x ∈ Ico a 0, 0 < OmegaSq x)
    (hrv : ∀ x ∈ Ico a 0, 0 < derivWithin r (Ico a 0) x)
    (hODE : ∀ x ∈ Ico a 0, HasDerivWithinAt (fun t => Real.log (OmegaSq t))
      (Eps290.interiorLapseCoefficient a 0 r phi x) (Ico a 0) x)
    (hbase : OmegaSq a = 1)
    (hrbase : derivWithin r (Ico a 0) a = 1 / 2) :
    ∃ OmegaEpsSq : ℝ → ℝ, ContDiffOn ℝ ∞ OmegaEpsSq (Ico a 0) ∧
      (∀ x ∈ Ico a 0, 0 < OmegaEpsSq x) ∧ OmegaEpsSq a = 1 ∧
      (∀ x ∈ Ico a 0, HasDerivWithinAt (fun t => Real.log (OmegaEpsSq t))
        (Eps290.interiorLapseCoefficient a eps r phi x) (Ico a 0) x) ∧
      (∀ other : ℝ → ℝ, (∀ x ∈ Ico a 0, 0 < other x) → other a = 1 →
        (∀ x ∈ Ico a 0, HasDerivWithinAt (fun t => Real.log (other t))
          (Eps290.interiorLapseCoefficient a eps r phi x) (Ico a 0) x) →
        EqOn other OmegaEpsSq (Ico a 0)) ∧
      ∀ v ∈ Ico a 0,
        r v - garfinkleR (a,v) = r v - garfinkleR (a,v) ∧
        Real.log (OmegaEpsSq v / derivWithin r (Ico a 0) v) -
          Real.log (garfinkleGamma ((1-eps)*c) (a,v)) =
          (1-eps)^2 * (Real.log (OmegaSq v / derivWithin r (Ico a 0) v) -
            Real.log (garfinkleGamma c (a,v))) ∧
        (1-eps)*phi v - garfinklePhi ((1-eps)*c) (a,v) =
          (1-eps)*(phi v - garfinklePhi c (a,v)) := by
  obtain ⟨OE,hreg,hpos,hvertex,hode,hunique⟩ :=
    Eps290.nonCollapsingDataOnUEpsilonDefinition_lapseOdeInterior ha eps hr hphi hrv
  exact ⟨OE,hreg,hpos,hvertex,hode,hunique,
    Eps290.differenceWithGarOnCEps_of_characteristicODEs ha
      (hr.of_le (by simp)) hOmega hpos hrv hODE hode hbase hvertex hrbase⟩

/-- Graph node P:region-i-epsilon-proposition#difference-with-gar-on-c-eps
(source L2509–2512). Any fields realizing the prescribed radius, scalar and
positive-lapse ODE data have the three source boundary differences, in order.
The radius and scalar of the perturbed data remain independent fields. -/
theorem regionIEpsilonProposition_differenceWithGarOnCEps_realization
    {a eps c : ℝ} (ha : a < 0)
    {r phi OmegaSq rE phiE OmegaEpsSq : ℝ → ℝ}
    (hr : ContDiffOn ℝ 2 r (Ico a 0))
    (hOmega : ∀ x ∈ Ico a 0, 0 < OmegaSq x)
    (hOmegaEps : ∀ x ∈ Ico a 0, 0 < OmegaEpsSq x)
    (hrv : ∀ x ∈ Ico a 0, 0 < derivWithin r (Ico a 0) x)
    (hODE : ∀ x ∈ Ico a 0, HasDerivWithinAt (fun t => Real.log (OmegaSq t))
      (Eps290.interiorLapseCoefficient a 0 r phi x) (Ico a 0) x)
    (hODEEps : ∀ x ∈ Ico a 0, HasDerivWithinAt (fun t => Real.log (OmegaEpsSq t))
      (Eps290.interiorLapseCoefficient a eps r phi x) (Ico a 0) x)
    (hbase : OmegaSq a = 1) (hbaseEps : OmegaEpsSq a = 1)
    (hrbase : derivWithin r (Ico a 0) a = 1 / 2)
    (hrE : EqOn rE r (Ico a 0))
    (hphiE : ∀ v ∈ Ico a 0, phiE v = (1-eps)*phi v) :
    ∀ v ∈ Ico a 0,
      rE v - garfinkleR (a,v) = r v - garfinkleR (a,v) ∧
      Real.log (OmegaEpsSq v / derivWithin rE (Ico a 0) v) -
        Real.log (garfinkleGamma ((1-eps)*c) (a,v)) =
        (1-eps)^2 * (Real.log (OmegaSq v / derivWithin r (Ico a 0) v) -
          Real.log (garfinkleGamma c (a,v))) ∧
      phiE v - garfinklePhi ((1-eps)*c) (a,v) =
        (1-eps)*(phi v - garfinklePhi c (a,v)) := by
  intro v hv
  obtain ⟨hR,hG,hP⟩ := Eps290.differenceWithGarOnCEps_of_characteristicODEs
    ha hr hOmega hOmegaEps hrv hODE hODEEps hbase hbaseEps hrbase v hv
  refine ⟨by rw [hrE hv], ?_, ?_⟩
  · rw [derivWithin_congr hrE (hrE hv)]
    exact hG
  · rw [hphiE v hv]
    exact hP

end CriticalCollapse.EpsChainA
