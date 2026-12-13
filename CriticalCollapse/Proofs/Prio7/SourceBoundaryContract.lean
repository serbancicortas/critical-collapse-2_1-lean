module

public import CriticalCollapse.Proofs.RrChainA.AnomalyOnCone
public import CriticalCollapse.Proofs.RrChainA.TableActual

@[expose] public section
namespace CriticalCollapse.Prio7
open Set Filter Topology GammaCe NCData Elem Ri211 Riabc272 Ria279 Rrx294

/-- Graph node R63B-1 (RR-63B-STEPS, sections 1.3 and 2): every
boundary jet and the exact lapse anomaly on the original admissible range.
The background cutoff is fixed before the source cutoffs uRR, epsRR and
all cone/epsilon/solution indices. No smaller cone interval is returned.
The source development and its full centre datum are standing objects;
this theorem asserts identities and does not construct that development. -/
theorem r63b1_sourceContract {n : ℕ} {L : ℝ} (hn : 4 ≤ n) (hL : L < 0) :
    ∃ U > 0, U ≤ 1 ∧
    ∀ uRR epsRR : ℝ, uRR ≤ U → epsRR ≤ 1/16 →
    ∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
    ∀ uIn ∈ Ico (-uRR) (0 : ℝ),
    ∀ eps ∈ Ioo (0 : ℝ) (min epsRR (eps1 uIn)),
    ∀ D : NonCollapsingSolutionData (uEps eps) (epsilonSeam c L eps) eps L,
    D.domain = regionK (c^2) (curveCoeffEps c L 0) uIn →
    HasCenterData D.domain (phiCenterLog c) D.OmegaSq D.radius D.phi →
    let a := uEps eps
    let b := epsilonSeam c L eps
    (∀ k : ℕ, ∀ v ∈ Icc a b,
      iteratedDerivWithin k (fun v => D.radiusEps (a,v)-garfinkleR (a,v)) (Icc a b) v =
        iteratedDerivWithin k (fun v => D.radius (a,v)-garfinkleR (a,v)) (Icc a b) v ∧
      iteratedDerivWithin k (fun v => D.phiEps (a,v)-garfinklePhi ((1-eps)*c) (a,v)) (Icc a b) v =
        (1-eps)*iteratedDerivWithin k (fun v => D.phi (a,v)-garfinklePhi c (a,v)) (Icc a b) v ∧
      iteratedDerivWithin k (fun v =>
        Real.log (D.OmegaEpsSq (a,v)/partialV D.domainEps D.radiusEps (a,v))-
          Real.log (garfinkleGamma ((1-eps)*c) (a,v))) (Icc a b) v =
        (1-eps)^2*iteratedDerivWithin k (fun v =>
          Real.log (D.OmegaSq (a,v)/partialV D.domain D.radius (a,v))-
            Real.log (garfinkleGamma c (a,v))) (Icc a b) v ∧
      iteratedDerivWithin k (fun v =>
        Real.log (D.OmegaEpsSq (a,v))-Real.log (garfinkleGamma ((1-eps)*c) (a,v)/2)) (Icc a b) v =
        (1-eps)^2*iteratedDerivWithin k (fun v =>
          Real.log (D.OmegaSq (a,v))-Real.log (garfinkleGamma c (a,v)/2)) (Icc a b) v +
        iteratedDerivWithin k (fun v =>
          eps*(2-eps)*Real.log (2*partialV D.domain D.radius (a,v))) (Icc a b) v) ∧
    eps*(2-eps)*Real.log (2*partialV D.domain D.radius (a,a)) = 0 := by
  obtain ⟨U,hU,hU1,H⟩ := RrChainA.r63b1_boundaryJets_source hn hL
  refine ⟨U,hU,hU1,?_⟩
  intro uRR epsRR huRR heRR c hc uIn hu eps he D hdom hd a b
  have hcut : |uIn| ≤ U := by
    rw [abs_of_neg hu.2]
    linarith only [hu.1,huRR]
  have he16 : eps ≤ 1/16 :=
    (he.2.trans_le (min_le_left _ _)).le.trans heRR
  obtain ⟨hc0,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have hce : cEps c eps ≠ 0 := sq_pos_iff.mp (by
    linarith only [(rrP_parameterShifts hc0 hc1 he.1.le he16).2.2.2.1])
  have hb : b < 0 := vCurveEps_neg c L eps a hL hce (uEps_neg he.1)
  have hparam : (c^2,curveCoeffEps c L 0) ∈ campaignParameters n L := by
    simpa only [cEps,sub_zero,one_mul] using
      r63b3srcClipped_epsParameters8 hn hL hc (by norm_num : (0 : ℝ) ≤ 0)
        (by norm_num : (0 : ℝ) ≤ 1/16)
  exact H c (curveCoeffEps c L 0) uIn a b eps hparam hu.2 hcut D hdom hd hb

/-- Graph node RR-F1-H (RR-F1-DOWNSTREAM, section 0): the complete
anomaly identities, upper bounds, strict lower bound and centre/right-limit
clauses on the original source cone and epsilon range. Both constants and
the background cutoff precede the fixed source thresholds; the full
original range is retained for every admissible source solution. -/
theorem rrF1H_sourceContract {n : ℕ} {L : ℝ} (hn : 4 ≤ n) (hL : L < 0) :
    ∃ C > 0, ∃ b > 0, ∃ U > 0, U ≤ 1 ∧
    ∀ uRR epsRR : ℝ, uRR ≤ U → epsRR ≤ 1/16 →
    ∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
    ∀ uIn ∈ Ico (-uRR) (0 : ℝ),
    ∀ eps ∈ Ioo (0 : ℝ) (min epsRR (eps1 uIn)),
    ∀ D : NonCollapsingSolutionData (uEps eps) (epsilonSeam c L eps) eps L,
    D.domain = regionK (c^2) (curveCoeffEps c L 0) uIn →
    HasCenterData D.domain (phiCenterLog c) D.OmegaSq D.radius D.phi →
    let a := uEps eps
      let I := Icc a (epsilonSeam c L eps)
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
          0 < b*eps*|L| *|a|^(c^2+2)*|v|^(-c^2-1) ∧
          b*eps*|L| *|a|^(c^2+2)*|v|^(-c^2-1) ≤ h1 v)) ∧
      H a = 0 ∧ h1 a = 0 ∧ h2 a = eps*(2-eps)*|L|/2 ∧
      Tendsto h1 (𝓝[>] a) (𝓝 0) ∧ Tendsto h2 (𝓝[>] a) (𝓝 (eps*(2-eps)*|L|/2)) := by
  obtain ⟨C,hC,b,hb,U,hU,hU1,H⟩ := RrChainA.rrF1H_onPrescribedCone hn hL
  refine ⟨C,hC,b,hb,U,hU,hU1,?_⟩
  intro uRR epsRR huRR heRR c hc uIn hu eps he D hdom hd
  have hcut : |uIn| ≤ U := by
    rw [abs_of_neg hu.2]
    linarith only [hu.1,huRR]
  have he16 : eps ≤ 1/16 :=
    (he.2.trans_le (min_le_left _ _)).le.trans heRR
  exact H c uIn eps hc hu.2 hcut he.1 he16 D hdom hd

end CriticalCollapse.Prio7
