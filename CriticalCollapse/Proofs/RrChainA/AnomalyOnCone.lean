module

public import CriticalCollapse.Proofs.RrChainA.AnomalyLower
public import CriticalCollapse.Proofs.RrChainA.AnomalyCenterLimits
public import CriticalCollapse.Proofs.RrChainA.BoundaryActual

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set Filter Topology GarfExact Ri211 Riabc272 Ria279 Rij276 DoubleNull NCData Rrx294 GammaCe Elem

/-- Graph node RR-F1-H (RR-F1-DOWNSTREAM L7–26), prescribed-data
assembly: on the actual outgoing interval [u_epsilon,v_epsilon], the exact
lapse identity, both derivative identities, all three uniform upper bounds,
the strictly positive H-low bound, and both exact corner values/right limits
hold together. The source solution/data carrier must still be instantiated
from the full outgoing-data development, and the common source cutoff must
include the explicit background threshold of rrF1H_backgroundLogLower. -/
theorem rrF1H_onPrescribedCone {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ C > 0, ∃ b > 0, ∃ U > 0, U ≤ 1 ∧ ∀ c uIn eps : ℝ,
      c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) → uIn < 0 → |uIn| ≤ U →
      0 < eps → eps ≤ 1/16 →
      ∀ D : NonCollapsingSolutionData (uEps eps) (epsilonSeam c Λ eps) eps Λ,
      D.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn →
      HasCenterData D.domain (phiCenterLog c) D.OmegaSq D.radius D.phi →
      let a := uEps eps
      let I := Icc a (epsilonSeam c Λ eps)
      let H := fun v => eps*(2-eps)*Real.log (2*partialV D.domain D.radius (a,v))
      let h1 := fun v => eps*(2-eps)*
        (partialV D.domain (partialV D.domain D.radius) (a,v)/partialV D.domain D.radius (a,v))
      let h2 := fun v => eps*(2-eps)*
        (partialV D.domain (partialV D.domain (partialV D.domain D.radius)) (a,v)/
          partialV D.domain D.radius (a,v)-
          (partialV D.domain (partialV D.domain D.radius) (a,v)/partialV D.domain D.radius (a,v))^2)
      (∀ v ∈ I,
        Real.log (D.OmegaEpsSq (a,v))-Real.log (garfinkleGamma ((1-eps)*c) (a,v)/2) =
          (1-eps)^2*(Real.log (D.OmegaSq (a,v))-Real.log (garfinkleGamma c (a,v)/2))+H v ∧
        HasDerivWithinAt H (h1 v) I v ∧ HasDerivWithinAt h1 (h2 v) I v ∧
        |H v| ≤ C*eps*|a|^(2-c^2*(c^2+1)) ∧
        |h1 v| ≤ C*eps*|a|^(c^2+2)*|v|^(-c^2-1) ∧
        |h2 v| ≤ C*eps*|a|^(c^2+2)*|v|^(-c^2-2) ∧
        (|v| ≤ |a|/4 →
          0 < b*eps*|Λ| *|a|^(c^2+2)*|v|^(-c^2-1) ∧
          b*eps*|Λ| *|a|^(c^2+2)*|v|^(-c^2-1) ≤ h1 v)) ∧
      H a = 0 ∧ h1 a = 0 ∧ h2 a = eps*(2-eps)*|Λ|/2 ∧
      Tendsto h1 (𝓝[>] a) (𝓝 0) ∧ Tendsto h2 (𝓝[>] a) (𝓝 (eps*(2-eps)*|Λ|/2)) := by
  obtain ⟨C,hC,UU,hUU,hUU1,HU⟩ := rrF1H_upperBounds hn hΛ
  obtain ⟨b,hb,UL,hUL,_hUL1,HL⟩ := rrF1H_lowerBound hn hΛ
  obtain ⟨CI,hCI,UI,hUI,_hUI1,HI⟩ := rr63aU_inputs7 hn hΛ
  let U := min UU (min UL UI)
  refine ⟨C,hC,b,hb,U,lt_min hUU (lt_min hUL hUI),(min_le_left _ _).trans hUU1,?_⟩
  intro c uIn eps hc huIn hcut he0 he1 D hdom hdata a I H h1 h2
  have heOne : eps ≤ 1 := he1.trans (by norm_num)
  have hs : IsDoubleNullSolution 2 Λ D.domain D.OmegaSq D.radius D.phi :=
    ⟨le_rfl,D.solution.2.1,D.solution.2.2.1.of_le (by norm_num),
      D.solution.2.2.2.1.of_le (by norm_num),D.solution.2.2.2.2.1.of_le (by norm_num),
      D.solution.2.2.2.2.2⟩
  have hs' := hs
  have hd' := hdata
  rw [hdom] at hs' hd'
  have hpar : (c^2,curveCoeffEps c Λ 0) ∈ campaignParameters n Λ := by
    simpa only [cEps,sub_zero,one_mul] using
      r63b3srcClipped_epsParameters8 hn hΛ hc (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 1/16)
  have hcutI : |uIn| ≤ UI := hcut.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hK := rrP_curveCoefficient_pos (c := c) (eps := 0) hΛ
  obtain ⟨hc0,hc1⟩ := rrP_sourceParameterBounds hn hc
  have hP1 := riaBc_threshold_p1 hΛ (show 3/4 ≤ c^2 by linarith only [hc0]) hc1 hK huIn
    (hcutI.trans (HI c (curveCoeffEps c Λ 0) uIn hpar huIn hcutI).1)
  have ht : (a,a) ∈ regionK (c^2) (curveCoeffEps c Λ 0) uIn := by
    rw [← hdom]
    exact D.cone _ ⟨le_rfl,D.hab.le⟩
  have hcE : cEps c eps ≠ 0 := sq_pos_iff.mp
    (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3/4)
      (rrP_parameterShifts hc0 hc1 he0.le he1).2.2.2.1.le)
  have hbEnd : epsilonSeam c Λ eps < 0 := vCurveEps_neg c Λ eps (uEps eps) hΛ hcE (uEps_neg he0)
  have hcenter := rrF1H_centerAnomalies hΛ hK huIn hP1 hs' hd' ht eps
  have hlimits := rrF1H_centerRightLimits hΛ hK huIn hP1 hs' hd' ht eps
  rw [← hdom] at hcenter hlimits
  refine ⟨?_,r63b1_anomalyVertex eps D.dRadius_vertex,hcenter.1,hcenter.2,hlimits.1,hlimits.2⟩
  intro v hv
  have hp := D.cone v hv
  rw [hdom] at hp
  have hup := HU c uIn hc huIn (hcut.trans (min_le_left _ _)) D.OmegaSq D.radius D.phi
    hs' hd' eps ⟨he0.le,heOne⟩ (a,v) hp
  rw [← hdom] at hup
  refine ⟨(r63b1_boundaryValues D hbEnd c v hv).2.2.2,
    rrF1H_firstDerivative D hv,rrF1H_secondDerivative D hv,hup.1,hup.2.1,hup.2.2,?_⟩
  intro hquarter
  have hl := HL c uIn eps hc huIn
    (hcut.trans ((min_le_right _ _).trans (min_le_left _ _))) he0 heOne D.OmegaSq D.radius D.phi
    hs' hd' (a,v) hp hquarter
  rw [← hdom] at hl
  exact hl

end CriticalCollapse.RrChainA
