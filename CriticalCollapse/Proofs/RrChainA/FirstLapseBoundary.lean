module

public import CriticalCollapse.Proofs.RrChainA.ClippedConeWeightedScalar
public import CriticalCollapse.Proofs.RrChainA.FirstLapseTransport
public import CriticalCollapse.Proofs.Rij276.LapseIdentity

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set DoubleNull GarfExact NCData Elem Ri211 Ria279 Riabc272 Rij276 GammaCe Rrx294

/-- R63B-4 K2a and K4d, RR-F1-L1 (Table T2-L1; arXiv v1 L.1203 and L1164):
the clean part of the first jet on the actual outgoing cone satisfies
both converted source weights. The anomaly is transported separately. -/
theorem rrF1L1_firstBoundaryConverted {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ B > 0, ∃ U > 0, ∃ epsB > 0, epsB ≤ 1/16 ∧
      ∀ c eps uIn : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
      0 < eps → eps ≤ epsB → uIn < 0 → |uIn| ≤ U →
      let a := uEps eps
      let b := epsilonSeam c Λ eps
      let G := regionIEps uIn a c Λ eps
      let ce := cEps c eps
      let δ := (1-ce^2)*(3+2*ce^2)/2
      ∀ D : NonCollapsingSolutionData a b eps Λ,
        D.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn →
        HasCenterData D.domain (phiCenterLog c) D.OmegaSq D.radius D.phi →
        let Q := fun v => (1-eps)^2*derivWithin (fun w =>
          Real.log (D.OmegaSq (a,w))-Real.log (garfinkleGamma c (a,w)/2)) (Icc a b) v
        ∀ p ∈ G, a < p.2 →
          |Q p.2| ≤ B*(|p.1|^δ*Real.sqrt (|p.1|/|p.2|)) ∧
          ∀ R, (p.2-p.1)/4 ≤ R →
            |Q p.2| ≤ B*R*(|p.1|^(ce^2+1/2)*|p.2|^(-ce^2-1/2)) := by
  obtain ⟨_,_,C,hC,U0,hU0,_,H⟩ := rr63aU_estimates7 hn hΛ
  obtain ⟨UT,hUT,_,e,he,he16,HT⟩ := r63b2_actualTable hn hΛ
  refine ⟨(2:ℝ)^60*C,by positivity,min U0 UT,lt_min hU0 hUT,e,he,he16,?_⟩
  intro c eps uIn hc heps hecut huIn hU a b G ce δ D hDB hd Q p hp ha
  obtain ⟨hc0,hc1⟩ := rrP_sourceParameterBounds hn hc
  have hShift := Rrx294.rrP_parameterShifts hc0 hc1 heps.le (hecut.trans he16)
  have hce : ce ≠ 0 := sq_pos_iff.mp (by linarith only [hShift.2.2.2.1])
  have hb0 : b < 0 := vCurveEps_neg c Λ eps a hΛ hce (uEps_neg heps)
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
  let L := logLapseError D.OmegaSq c
  let qbg := partialV BG L (a,p.2)
  have hD0 : BG ⊆ D0 := regionK_subset_D0 (rrP_curveCoefficient_pos hΛ)
  have hGarf := Model2.isDoubleNullSolution_mono (garfExact_solution c 2 le_rfl) hD0 hSol.2.1
  have hL : ContDiffOn ℝ 1 L BG := by
    exact ((hSol.2.2.1.of_le (by norm_num)).log
      (fun t ht => (hSol.2.2.2.2.2.1 t ht).ne')).sub
      ((hGarf.2.2.1.of_le (by norm_num)).log
        (fun t ht => (hGarf.2.2.2.2.2.1 t ht).ne'))
  have hTrace : EqOn (fun w => Real.log (D.OmegaSq (a,w))-
      Real.log (garfinkleGamma c (a,w)/2)) (fun w => L (a,w)) (Icc a b) := by
    intro v hv
    dsimp [L,logLapseError]
    rw [LocexRi184.garfinkleGamma_eq _ (show (a,v) ∈ garfinkleDomain from ⟨hv.1,hv.2.trans_lt hb0⟩)]
    simp [GarfExact.gamma]
  have hDeriv := trace_hasDerivWithinAt (D := BG) (a := a) (b := b)
    (fun v hv => by simpa only [BG,← hDB] using D.cone v hv)
    (hL.differentiableOn one_ne_zero _ hq)
  have hQ : Q p.2 = (1-eps)^2*qbg := by
    dsimp only [Q,qbg]
    rw [(hDeriv.congr_of_mem hTrace hv).derivWithin (uniqueDiffOn_Icc D.hab _ hv)]
  have hCoef : |(1-eps)^2| ≤ 1 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    have he1 := hecut.trans he16
    nlinarith only [heps,he1,mul_nonneg heps.le (show 0 ≤ 2-eps by linarith)]
  have Hbg := H c (curveCoeffEps c Λ 0) uIn hparam huIn (hU.trans (min_le_left _ _))
    D.OmegaSq D.radius D.phi hSol hdBG
  have hrow := Hbg.2.1 (a,p.2) hq
  have hrow' := Hbg.2.2.1.2.2.2 (a,p.2) hq
  have hpow {u v d : ℝ} (hu : 0 < |u|) :
      |u|^d*Real.sqrt (|u|/|v|) = |u|^(d+1/2)*|v|^(-(1:ℝ)/2) := by
    rw [Real.sqrt_eq_rpow,Real.div_rpow (abs_nonneg _) (abs_nonneg _),div_eq_mul_inv,
      ← Real.rpow_neg (abs_nonneg _),← mul_assoc,← Real.rpow_add hu]
    rw [neg_div]
  have hWeightA := hpow (u := a) (v := p.2) (d := (1-c^2)*(3+2*c^2)/2) (abs_pos.mpr (uEps_neg heps).ne)
  have hWeightP := hpow (u := p.1) (v := p.2) (d := δ) (abs_pos.mpr (hp.2.1.trans_lt (uEps_neg heps)).ne)
  let i : Fin 13 := 9
  let j : Fin 13 := 10
  have hT := HT c eps uIn hc heps hecut huIn (hU.trans (min_le_right _ _))
    D.OmegaSq D.radius D.phi hSol hdBG p hp ha
  have hT1 := hT {i} C qbg (Q p.2) ((1-eps)^2) hC.le hCoef hQ (by
    have hh : |qbg| ≤ C*|a|^((1-c^2)*(3+2*c^2)/2)*Real.sqrt (|a|/|p.2|) :=
      hrow.2.2.2.2.2.2.2.1
    rw [mul_assoc,hWeightA] at hh
    simpa [i,tableT2Radius,tableT2U,tableT2V,mul_assoc] using hh)
  have hT2 := hT {j} C qbg (Q p.2) ((1-eps)^2) hC.le hCoef hQ (by
    have hh : |qbg| ≤ C*D.radius (a,p.2)*(|a|^(c^2+1/2)*|p.2|^(-c^2-1/2)) :=
      hrow'.2.2.1
    simpa [j,tableT2Radius,tableT2U,tableT2V,mul_assoc] using hh)
  constructor
  · have hh : |Q p.2| ≤ (2:ℝ)^50*C*(|p.1|^δ*Real.sqrt (|p.1|/|p.2|)) := by
      rw [hWeightP]
      simpa [i,tableT2Radius,tableT2U,tableT2V,ce,δ,mul_assoc] using hT1.1
    apply hh.trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ)^50 ≤ 2^60) hC.le) (by positivity)
  · intro R hR
    have hh := hT2.2 R hR
    simpa [j,tableT2Radius,tableT2U,tableT2V,mul_assoc,Real.rpow_one] using hh

end CriticalCollapse.RrChainA
