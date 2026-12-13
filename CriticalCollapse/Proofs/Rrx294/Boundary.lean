module

public import CriticalCollapse.Proofs.GammaCe.GammaFormula
public import CriticalCollapse.Proofs.LocexRi184.Scaling

@[expose] public section
namespace CriticalCollapse.Rrx294
open Set GammaCe

/-- Graph node R63B-1: the logarithmic lapse
anomaly follows algebraically from the two gamma scaling identities. -/
theorem r63b1_lapseAnomaly {O OE d G GE eps : ℝ}
    (hO : 0 < O) (hOE : 0 < OE) (hd : 0 < d) (hG : 0 < G) (hGE : 0 < GE)
    (hgamma : Real.log (OE / d) = (1 - eps) ^ 2 * Real.log (O / d) +
      eps * (2 - eps) * Real.log 2)
    (hgar : Real.log GE = (1 - eps) ^ 2 * Real.log G +
      eps * (2 - eps) * Real.log 2) :
    Real.log OE - Real.log (GE / 2) =
      (1 - eps) ^ 2 * (Real.log O - Real.log (G / 2)) +
        eps * (2 - eps) * Real.log (2 * d) := by
  rw [Real.log_div hOE.ne' hd.ne', Real.log_div hO.ne' hd.ne'] at hgamma
  rw [Real.log_div hGE.ne' (by norm_num), Real.log_div hG.ne' (by norm_num),
    Real.log_mul (by norm_num) hd.ne', hgar]
  nlinarith [hgamma]

/-- Graph node R63B-1: the exact source
boundary values, expressed with actual solution fields, frozen Garfinkle fields,
and within-domain radius derivatives. The quotient by two is the Garfinkle lapse.
This is the zero-order source step, not a claim of the all-orders node. -/
theorem r63b1_boundaryValues {a b eps Λ : ℝ}
    (D : NonCollapsingSolutionData a b eps Λ) (hb : b < 0) (c : ℝ) :
    ∀ v ∈ Icc a b,
      D.radiusEps (a, v) - garfinkleR (a, v) =
        D.radius (a, v) - garfinkleR (a, v) ∧
      D.phiEps (a, v) - garfinklePhi ((1 - eps) * c) (a, v) =
        (1 - eps) * (D.phi (a, v) - garfinklePhi c (a, v)) ∧
      Real.log (D.OmegaEpsSq (a, v) / partialV D.domainEps D.radiusEps (a, v)) -
          Real.log (garfinkleGamma ((1 - eps) * c) (a, v)) =
        (1 - eps) ^ 2 *
          (Real.log (D.OmegaSq (a, v) / partialV D.domain D.radius (a, v)) -
            Real.log (garfinkleGamma c (a, v))) ∧
      Real.log (D.OmegaEpsSq (a, v)) - Real.log (garfinkleGamma ((1 - eps) * c) (a, v) / 2) =
        (1 - eps) ^ 2 *
          (Real.log (D.OmegaSq (a, v)) - Real.log (garfinkleGamma c (a, v) / 2)) +
          eps * (2 - eps) * Real.log (2 * partialV D.domain D.radius (a, v)) := by
  intro v hv
  have hp : (a, v) ∈ garfinkleDomain := ⟨hv.1, hv.2.trans_lt hb⟩
  obtain ⟨_, hGscale, hφscale⟩ := LocexRi184.regionIEpsilonProposition_garfinkleCScaling c eps (a,v) hp
  have hGpos : 0 < garfinkleGamma c (a,v) := by
    rw [LocexRi184.garfinkleGamma_eq c hp]
    exact mul_pos (by norm_num) (GarfExact.garfExact_lapse_pos c (a,v)).1
  have hGEpos : 0 < garfinkleGamma ((1-eps)*c) (a,v) := by
    rw [LocexRi184.garfinkleGamma_eq _ hp]
    exact mul_pos (by norm_num) (GarfExact.garfExact_lapse_pos _ (a,v)).1
  have hGlog : Real.log (garfinkleGamma ((1 - eps) * c) (a,v)) =
      (1-eps)^2 * Real.log (garfinkleGamma c (a,v)) + eps*(2-eps)*Real.log 2 := by
    rw [hGscale, Real.log_mul (Real.rpow_pos_of_pos (by norm_num) _).ne'
      (Real.rpow_pos_of_pos hGpos _).ne', Real.log_rpow (by norm_num), Real.log_rpow hGpos]
    ring
  have hγ := gammaFormulaOnCEps_of_solutionData D hv
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [D.radius_data v hv]
  · rw [D.scalar_data v hv, hφscale]
    ring
  · rw [hγ, hGlog]
    ring
  · rw [D.dRadius_eq hv] at hγ
    exact r63b1_lapseAnomaly (D.solution.2.2.2.2.2.1 (a,v) (D.cone v hv))
      (D.solutionEps.2.2.2.2.2.1 (a,v) (D.coneEps v hv))
      (D.dRadius_pos v hv) hGpos hGEpos hγ hGlog

/-- Graph node R63B-1: exact scaled trace
identities propagate to all within-interval tangential jets. No global
smoothness premise or extension is required for this scalar-field identity. -/
theorem r63b1_scaledTraceJets {f g : ℝ → ℝ} {S : Set ℝ} {coeff : ℝ}
    (hfg : EqOn f (fun v => coeff * g v) S) (k : ℕ) :
    ∀ v ∈ S, iteratedDerivWithin k f S v = coeff * iteratedDerivWithin k g S v := by
  intro v hv
  rw [iteratedDerivWithin_congr hfg hv, iteratedDerivWithin_const_mul_field]

/-- Graph node R63B-1: the source anomaly
vanishes at the normalized vertex. -/
theorem r63b1_anomalyVertex (eps : ℝ) {d : ℝ} (hd : d = 1 / 2) :
    eps * (2 - eps) * Real.log (2 * d) = 0 := by
  rw [hd]
  norm_num

end CriticalCollapse.Rrx294
