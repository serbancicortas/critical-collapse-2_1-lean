module

public import CriticalCollapse.Proofs.RrChainA.FirstLapseBoundary

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set DoubleNull GarfExact NCData Elem Ri211 Ria279 Riabc272 Rij276 Rrx294 GammaCe

/-- K5d/K6d, Table T2-L2 and T2-L3. The clean background second
and third lapse jets convert to the perturbed weights before adding
the signed physical seam anomalies. -/
theorem rrF1L1_higherBoundaryConverted {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ B > 0, ∃ U > 0, ∃ e > 0, e ≤ 1/16 ∧
    ∀ c eps uIn : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
      0 < eps → eps ≤ e → uIn < 0 → |uIn| ≤ U →
      let a := uEps eps
      let b := epsilonSeam c Λ eps
      let G := regionIEps uIn a c Λ eps
      let ce := cEps c eps
      ∀ D : NonCollapsingSolutionData a b eps Λ,
        D.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn →
        HasCenterData D.domain (phiCenterLog c) D.OmegaSq D.radius D.phi →
        let L := logLapseError D.OmegaSq c
        ∀ p ∈ G, a < p.2 →
          |(1-eps)^2*(partialV D.domain (partialV D.domain L) (a,p.2)+Λ/2)| ≤
            B*(|p.1|/|p.2|)^(ce^2+1) ∧
          |(1-eps)^2*partialV D.domain (partialV D.domain (partialV D.domain L)) (a,p.2)| ≤
            B*(|p.1|^(ce^2+1)*|p.2|^(-ce^2-2)) := by
  obtain ⟨_,_,C,hC,U0,hU0,_,H⟩ := rr63aU_estimates7 hn hΛ
  obtain ⟨UT,hUT,_,e,he,he16,HT⟩ := r63b2_actualTable hn hΛ
  refine ⟨(2:ℝ)^50*C,by positivity,min U0 UT,lt_min hU0 hUT,e,he,he16,?_⟩
  intro c eps uIn hc heps hecut huIn hU a b G ce D hDB hd L p hp ha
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
  have Hbg := H c (curveCoeffEps c Λ 0) uIn hparam huIn (hU.trans (min_le_left _ _))
    D.OmegaSq D.radius D.phi hSol hdBG
  let i : Fin 13 := 11
  let j : Fin 13 := 12
  let k := (1-eps)^2
  let Q2 := partialV BG (partialV BG L) (a,p.2)+Λ/2
  let Q3 := partialV BG (partialV BG (partialV BG L)) (a,p.2)
  have hCoeff : |k| ≤ 1 := by
    dsimp only [k]
    rw [abs_of_nonneg (sq_nonneg _)]
    have he1 := hecut.trans he16
    nlinarith only [heps,he1,mul_nonneg heps.le (show 0 ≤ 2-eps by linarith)]
  have hBG0 : BG ⊆ D0 := regionK_subset_D0 (rrP_curveCoefficient_pos hΛ)
  have hRef := garfExact_solution c 2 le_rfl
  have hL1 : ContDiffOn ℝ 2 (fun q => Real.log (D.OmegaSq q)) BG :=
    hSol.2.2.1.log (fun q hq => (hSol.2.2.2.2.2.1 q hq).ne')
  have hL2 : ContDiffOn ℝ 2 (fun q => Real.log (lapse c q)) BG :=
    (hRef.2.2.1.log (fun q hq => (hRef.2.2.2.2.2.1 q hq).ne')).mono hBG0
  have hEq : EqOn (partialV BG L)
      (fun q => partialV BG (fun t => Real.log (D.OmegaSq t)) q-
        partialV BG (fun t => Real.log (lapse c t)) q) BG := fun q hq =>
    partialV_sub (hSol.2.1 q hq) (hL1.differentiableOn (by norm_num) q hq)
      (hL2.differentiableOn (by norm_num) q hq)
  have eQ2 : Q2 = partialV BG (partialV BG (fun q => Real.log (D.OmegaSq q))) (a,p.2) -
      partialV BG (partialV BG (fun q => Real.log (lapse c q))) (a,p.2) + Λ/2 := by
    dsimp only [Q2]
    rw [partialV_congr hEq hq,partialV_sub (hSol.2.1 _ hq)
      ((contDiffOn_partialV (n := 1) hL1 hSol.2.1).differentiableOn one_ne_zero _ hq)
      ((contDiffOn_partialV (n := 1) hL2 hSol.2.1).differentiableOn one_ne_zero _ hq)]
  have hRow2 := (Hbg.2.2.2.1 (a,p.2) hq).2.2.1
  have hRow3 := ((Hbg.2.2.2.2.1).2.2.2.2.1 (a,p.2) hq).2
  have hT := HT c eps uIn hc heps hecut huIn (hU.trans (min_le_right _ _))
    D.OmegaSq D.radius D.phi hSol hdBG p hp ha
  have hResult2 := (hT {i} C Q2 (k*Q2) k hC.le hCoeff rfl (by
    rw [← eQ2] at hRow2
    rw [Real.div_rpow (abs_nonneg _) (abs_nonneg _),div_eq_mul_inv,
      ← Real.rpow_neg (abs_nonneg _),show -(c^2+1) = -c^2-1 by ring] at hRow2
    simpa [i,tableT2Radius,tableT2U,tableT2V,mul_assoc] using hRow2)).1
  have hResult3 := (hT {j} C Q3 (k*Q3) k hC.le hCoeff rfl (by
    simpa [Q3,j,tableT2Radius,tableT2U,tableT2V,mul_assoc] using hRow3)).1
  change D.domain = BG at hDB
  rw [hDB]
  constructor
  · rw [Real.div_rpow (abs_nonneg _) (abs_nonneg _),div_eq_mul_inv (|p.1|^(ce^2+1)),
      ← Real.rpow_neg (abs_nonneg _),show -(ce^2+1) = -ce^2-1 by ring]
    simpa [Q2,k,i,ce,tableT2Radius,tableT2U,tableT2V,mul_assoc] using hResult2
  · simpa [Q3,k,j,ce,tableT2Radius,tableT2U,tableT2V,mul_assoc] using hResult3

end CriticalCollapse.RrChainA
