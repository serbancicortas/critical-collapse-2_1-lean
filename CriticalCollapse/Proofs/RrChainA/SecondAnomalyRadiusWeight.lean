module

public import CriticalCollapse.Proofs.RrChainA.AnomalyOnCone
public import CriticalCollapse.Proofs.RrChainA.RegionGeometry
public import CriticalCollapse.Proofs.RrChainA.FirstLapseTransport

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set NCData Elem Rrx294 GammaCe Ria279 Ri211

/-- R63B-4 K5g, corrected third-radius row. The actual H2 seam term
fits the third-radius weight, with the epsilon factor retained. -/
theorem r63b4_secondAnomalyRadiusWeight {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ B > 0, ∃ U > 0, ∃ e > 0, e ≤ 1/16 ∧
    ∀ c eps uIn : ℝ,
      c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) → 0 < eps → eps ≤ e →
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
      ∀ p ∈ G, (if a < p.2 then |h2 p.2| else 0) ≤
        B*eps*(|p.1|/|p.2|)^((cEps c eps)^2+2) := by
  obtain ⟨A,hA,_,_,U,hU,hU1,HA⟩ := rrF1H_onPrescribedCone hn hΛ
  obtain ⟨e,he,he16,HE⟩ := rrP_regionWidths hn hΛ
  refine ⟨256*A,by positivity,U,hU,e,he,he16,?_⟩
  intro c eps uIn hc heps he' hu huU a G D hDB hd h2 p hp
  by_cases ha : a < p.2
  · simp only [ha,ite_true]
    have hu1 : -1 ≤ uIn := by
      have hh := huU.trans hU1
      rw [abs_of_neg hu] at hh
      linarith
    obtain ⟨hu0,hv0,haU,hVU,_,_,_,hWidth⟩ := HE c eps uIn hc heps he' hu1 p hp
    obtain ⟨hc0,hc1⟩ := rrP_sourceParameterBounds hn hc
    have hSh := rrP_parameterShifts hc0 hc1 heps.le (he'.trans he16)
    have hce : cEps c eps ≠ 0 := sq_pos_iff.mp (by linarith only [hSh.2.2.2.1])
    have hMem := (rrP_outgoingTransportSegment hΛ hce (uEps_neg heps) hp ha.le).1
    have hAnomaly := ((HA c uIn eps hc hu huU heps (he'.trans he16) D hDB hd).1 p.2 hMem).2.2.2.2.2.1
    have hUpos := abs_pos.mpr hu0.ne
    have hVpos := abs_pos.mpr hv0.ne
    let X := |p.1|/|p.2|
    let d := (cEps c eps)^2
    have hXpos : 0 < X := div_pos hUpos hVpos
    have hX : 1 ≤ X := (one_le_div hVpos).2 hVU
    have hlogX := Real.log_nonneg hX
    have hPower : X^(c^2-d) ≤ 256 := by
      have hExponent : Real.log X*(c^2-d) ≤ (8:ℝ)*Real.log 2 := by
        calc
          _ ≤ Real.log X*(2*eps) := mul_le_mul_of_nonneg_left hSh.2.2.1 hlogX
          _ = 2*(eps*Real.log X) := by ring
          _ ≤ _ := by linarith only [hWidth]
      calc
        _ = Real.exp (Real.log X*(c^2-d)) := Real.rpow_def_of_pos hXpos _
        _ ≤ Real.exp ((8:ℝ)*Real.log 2) := Real.exp_le_exp.mpr hExponent
        _ = 256 := by
          have h8 := Real.exp_nat_mul (Real.log 2) 8
          rw [Real.exp_log (by norm_num : (0:ℝ) < 2)] at h8
          norm_num at h8 ⊢
          exact h8
    have hPow : X^(c^2+2) ≤ 256*X^(d+2) := by
      rw [show c^2+2 = (c^2-d)+(d+2) by ring,Real.rpow_add hXpos]
      exact mul_le_mul_of_nonneg_right hPower (Real.rpow_nonneg hXpos.le _)
    calc
      _ ≤ A*eps*|a|^(c^2+2)*|p.2|^(-c^2-2) := hAnomaly
      _ ≤ A*eps*|p.1|^(c^2+2)*|p.2|^(-c^2-2) := by gcongr
      _ = (A*eps)*X^(c^2+2) := by
        dsimp only [X]
        rw [Real.div_rpow hUpos.le hVpos.le,div_eq_mul_inv,← Real.rpow_neg hVpos.le,
          show -(c^2+2) = -c^2-2 by ring]
        ring
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_left hPow (mul_nonneg hA.le heps.le)
        nlinarith only [hh]
  · simp only [ha,ite_false]
    positivity

end CriticalCollapse.RrChainA
