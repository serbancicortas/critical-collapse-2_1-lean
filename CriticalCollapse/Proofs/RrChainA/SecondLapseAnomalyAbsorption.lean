module

public import CriticalCollapse.Proofs.RrChainA.AnomalyOnCone
public import CriticalCollapse.Proofs.RrChainA.AnomalyAbsorption
public import CriticalCollapse.Proofs.RrChainA.FirstLapseTransport

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set NCData Elem Rrx294 GammaCe Ria279 Ri211

/-- R63B-4 K5f and RR-F1-L1. The physical H2 anomaly is uniformly
bounded at the crude second-jet scale on the actual Region I strip. -/
theorem rrF1L1_secondAnomalyCrude {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ B > 0, ∃ U > 0, ∀ c eps uIn : ℝ,
    c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) → 0 < eps → eps ≤ 1/16 →
    uIn < 0 → |uIn| ≤ U →
    let a := uEps eps
    let G := regionIEps uIn a c Λ eps
    ∀ D : NonCollapsingSolutionData a (epsilonSeam c Λ eps) eps Λ,
    D.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn →
    HasCenterData D.domain (phiCenterLog c) D.OmegaSq D.radius D.phi →
    let h2 := fun v => eps*(2-eps)*
      (partialV D.domain (partialV D.domain (partialV D.domain D.radius)) (a,v)/
        partialV D.domain D.radius (a,v)-
        (partialV D.domain (partialV D.domain D.radius) (a,v)/
          partialV D.domain D.radius (a,v))^2)
    ∀ p ∈ G, (if a < p.2 then |h2 p.2| else 0) ≤ B*eps/|p.2|^2 := by
  obtain ⟨A,hA,_,_,U,hU,_,HA⟩ := rrF1H_onPrescribedCone hn hΛ
  obtain ⟨C,hC,HC⟩ := rrF1L1_actualAbsorptionWeight hn hΛ
  refine ⟨A*C,mul_pos hA hC,U,hU,?_⟩
  intro c eps uIn hc he he16 hu huU a G D hDB hd h2 p hp
  by_cases ha : a < p.2
  · simp only [ha,ite_true]
    obtain ⟨hc0,hc1⟩ := rrP_sourceParameterBounds hn hc
    have hSh := rrP_parameterShifts hc0 hc1 he.le he16
    have hce : (cEps c eps) ≠ 0 := sq_pos_iff.mp (by linarith only [hSh.2.2.2.1])
    have hMem := (rrP_outgoingTransportSegment hΛ hce (uEps_neg he) hp ha.le).1
    have hneg : p.2 < 0 := hMem.2.trans_lt (vCurveEps_neg c Λ eps a hΛ hce (uEps_neg he))
    have hV := abs_pos.mpr hneg.ne
    have hAnomaly := ((HA c uIn eps hc hu huU he he16 D hDB hd).1 p.2 hMem).2.2.2.2.2.1
    have hWeight := HC c eps uIn hc he he16 p hp
    refine hAnomaly.trans ?_
    rw [show -c^2-2 = -(c^2)+(-2) by ring,Real.rpow_add hV,
      show |p.2|^(-2:ℝ) = (|p.2|^2)⁻¹ by
        rw [show (-2:ℝ) = -(2:ℝ) by norm_num,Real.rpow_neg hV.le,Real.rpow_two]]
    calc
      _ = A*(eps*|a|^(c^2+2)*|p.2|^(-c^2))/|p.2|^2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hWeight.1.trans hWeight.2) hA.le)
        (sq_nonneg _)
  · simp only [ha,ite_false]
    positivity

end CriticalCollapse.RrChainA
