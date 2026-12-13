module

public import CriticalCollapse.Proofs.RrChainA.FirstLapseBoundary

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set DoubleNull GarfExact NCData Elem Ri211 Ria279 Riabc272 Rrx294 GammaCe

/-- K3b, Table T2-6. The unchanged cone radius gives the exact second
outgoing derivative and the full transferred radius weight. -/
theorem r63b4_outgoingRadiusSecondBoundary {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ B > 0, ∃ U > 0, ∃ e > 0, e ≤ 1/16 ∧
    ∀ c eps uIn : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
      0 < eps → eps ≤ e → uIn < 0 → |uIn| ≤ U →
      let a := uEps eps
      let b := epsilonSeam c Λ eps
      let G := regionIEps uIn a c Λ eps
      let ce := cEps c eps
      ∀ D : NonCollapsingSolutionData a b eps Λ,
        D.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn → D.domainEps = G →
        HasCenterData D.domain (phiCenterLog c) D.OmegaSq D.radius D.phi →
        ∀ p ∈ G, a < p.2 →
          |partialV G (partialV G D.radiusEps) (a,p.2)| ≤
            B*(p.2-p.1)*(|p.1|/|p.2|)^(ce^2+1) := by
  obtain ⟨_,_,C,hC,U0,hU0,_,H⟩ := rr63aU_estimates7 hn hΛ
  obtain ⟨UT,hUT,_,e,he,he16,HT⟩ := r63b2_actualTable hn hΛ
  refine ⟨(2:ℝ)^50*C,by positivity,min U0 UT,lt_min hU0 hUT,e,he,he16,?_⟩
  intro c eps uIn hc heps hecut huIn hU a b G ce D hDB hDE hd p hp ha
  obtain ⟨hc0,hc1⟩ := rrP_sourceParameterBounds hn hc
  have hShift := rrP_parameterShifts hc0 hc1 heps.le (hecut.trans he16)
  have hce : ce ≠ 0 := sq_pos_iff.mp (by linarith only [hShift.2.2.2.1])
  have hv := (rrP_outgoingTransportSegment hΛ hce (uEps_neg heps) hp ha.le).1
  let BG := regionK (c^2) (curveCoeffEps c Λ 0) uIn
  have hparam : (c^2,curveCoeffEps c Λ 0) ∈ campaignParameters n Λ := by
    simpa only [cEps,sub_zero,one_mul] using
      r63b3srcClipped_epsParameters8 hn hΛ hc (by norm_num : (0 : ℝ) ≤ 0)
        (by norm_num : (0 : ℝ) ≤ 1/16)
  have hSol : IsDoubleNullSolution 2 Λ BG D.OmegaSq D.radius D.phi := by
    rw [show BG = D.domain from hDB.symm]
    exact LocRi191.gtContU_solution_two D.solution
  have hdBG : HasCenterData BG (phiCenterLog c) D.OmegaSq D.radius D.phi := by
    simpa only [BG,← hDB] using hd
  have hq : (a,p.2) ∈ BG := by simpa only [BG,← hDB] using D.cone _ hv
  have hBaseGrad := D.solution.2.2.2.1.differentiableOn (by norm_num)
  have hEpsGrad := D.solutionEps.2.2.2.1.differentiableOn (by norm_num)
  have hJet (v : ℝ) (h : v ∈ Icc a b) :
      partialV D.domainEps D.radiusEps (a,v) = 1*partialV D.domain D.radius (a,v) :=
    partialV_eq_of_scaled_cone_data D.hab D.cone D.coneEps hBaseGrad hEpsGrad
      (fun w hw => by simpa only [one_mul] using D.radius_data w hw) h
  have hBase2 := (contDiffOn_partialV (n := 1)
    (D.solution.2.2.2.1.of_le (by norm_num)) D.solution.2.1).differentiableOn one_ne_zero
  have hEps2 := (contDiffOn_partialV (n := 1)
    (D.solutionEps.2.2.2.1.of_le (by norm_num)) D.solutionEps.2.1).differentiableOn one_ne_zero
  have hJet2 := partialV_eq_of_scaled_cone_data D.hab D.cone D.coneEps hBase2 hEps2 hJet hv
  change D.domainEps = G at hDE
  change D.domain = BG at hDB
  rw [hDE,hDB] at hJet2
  have Hbg := H c (curveCoeffEps c Λ 0) uIn hparam huIn (hU.trans (min_le_left _ _))
    D.OmegaSq D.radius D.phi hSol hdBG
  let i : Fin 13 := 6
  have hRow := (Hbg.2.1 (a,p.2) hq).2.2.2.2.2.2.2.2.2.2.2.1
  have hT := HT c eps uIn hc heps hecut huIn (hU.trans (min_le_right _ _))
    D.OmegaSq D.radius D.phi hSol hdBG p hp ha
  have hResult := hT {i} C _ _ 1 hC.le (by norm_num) hJet2 (by
    rw [Real.div_rpow (abs_nonneg _) (abs_nonneg _),div_eq_mul_inv,
      ← Real.rpow_neg (abs_nonneg _)] at hRow
    rw [show -(c^2+1) = -c^2-1 by ring] at hRow
    simpa [i,tableT2Radius,tableT2U,tableT2V,mul_assoc] using hRow)
  rw [Real.div_rpow (abs_nonneg _) (abs_nonneg _),div_eq_mul_inv,
    ← Real.rpow_neg (abs_nonneg _)]
  rw [show -(ce^2+1) = -ce^2-1 by ring]
  simpa [i,ce,tableT2Radius,tableT2U,tableT2V,mul_assoc] using hResult.1

end CriticalCollapse.RrChainA
