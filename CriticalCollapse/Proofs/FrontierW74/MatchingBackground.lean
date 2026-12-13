module

public import CriticalCollapse.Proofs.B0ChainB.PaperChart
public import CriticalCollapse.Proofs.MiscBGB.ParameterGeometry
public import CriticalCollapse.Proofs.RiiOwnerB.CenterRestriction
public import CriticalCollapse.Proofs.RrChainC.MatchingCurveDevelopmentAgreement
public import CriticalCollapse.Proofs.RrChainC.MatchingConeCarrier

@[expose] public section

namespace CriticalCollapse.FrontierW74

open Set B0 B0x287 Elem GammaCe NCData Ri211 Rrx294 RrChainA RrChainB

/-- Graph node RR-64-B2-SIDES (RR-64-B-C23 §2, T2 and B1). A matching
curve carrier whose background has the prescribed centre data uses the
standing background fields on the entire outgoing cone. The cutoff
comes from uniqueness on the common negative Region I domain. -/
theorem rr64b2Sides_matchingBackgroundTrace
    {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, ∀ uIn ∈ Ico (-U) 0, ∀ V₀ > 0,
    ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog (b0c n))
        (paperLapse n Ωb) (fun p => rb (toUV n p)) (fun p => φb (toUV n p)) →
    ∀ eps : ℝ,
      let c := b0c n
      let t := uEps eps
      let vEnd := epsilonSeam c Λ eps
      ∀ E : NonCollapsingSolutionData t vEnd eps Λ,
      E.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn →
      HasCenterData E.domain (phiCenterLog c) E.OmegaSq E.radius E.phi →
      ∀ v ∈ Icc t vEnd,
        E.radius (t,v) = rb (toUV n (t,v)) ∧ E.phi (t,v) = φb (toUV n (t,v)) := by
  obtain ⟨U,hU,_,H⟩ := MiscBGB.bgStrip_uniformUniqueness hn hΛ
  refine ⟨U,hU,?_⟩
  intro uIn hu V₀ hV₀ Ωb rb φb hsol hcenter eps c t vEnd E hDom hEcenter
  have hn₀ : (n:ℝ) ≠ 0 := by positivity
  have hc : c^2 = 1-1/(2*(n:ℝ)) := by
    change b0c n ^ 2 = _
    rw [b0c_sq_eq n hn]
    field_simp
  have hPar : (c^2,curveCoeffEps c Λ 0) ∈ Riabc272.campaignParameters n Λ := by
    simpa only [curveCoeffEps,Real.rpow_eq_pow,cEps,sub_zero,one_mul] using
      (MiscBGB.u9Bg_parameters hn (Lambda := Λ) (eps := 0) (shift := 0)
        hc le_rfl (by norm_num) le_rfl zero_le_one)
  have hAbs : |uIn| ≤ U := by
    rw [abs_of_neg hu.2]
    exact neg_le.mp hu.1
  have hSub : E.domain ⊆ b0D uIn := by
    rw [hDom]
    intro p hp
    exact ⟨hp.1,hp.2.2.1,hp.2.2.2.trans_lt
      (neg_neg_of_pos (mul_pos (rrP_curveCoefficient_pos hΛ)
        (Real.rpow_pos_of_pos (abs_pos.mpr hp.2.1.ne) _)))⟩
  have hPaper := LocRi191.gtContU_solution_two
    (B0ChainB.paperChart_solutionAndPartialV hn hu.2 hV₀ hsol).1
  have hS := Model2.isDoubleNullSolution_mono hPaper hSub E.solution.2.1
  have hSC := RiiOwnerB.centerData_restrict hPaper E.solution.2.1 hSub hcenter
  have hE := LocRi191.gtContU_solution_two E.solution
  have hEq := H c (curveCoeffEps c Λ 0) uIn hPar hu.2 hAbs
    E.OmegaSq E.radius E.phi (paperLapse n Ωb) (fun p => rb (toUV n p)) (fun p => φb (toUV n p))
    (hDom ▸ hE) (hDom ▸ hEcenter) (hDom ▸ hS) (hDom ▸ hSC)
  intro v hv
  have hp := E.cone v hv
  rw [hDom] at hp
  exact ⟨hEq.2.1 hp,hEq.2.2 hp⟩

/-- Graph node RR-64-B2-SIDES (RR-64-B-C23 §2, T2 and B1). If a
first-strip carrier retains the prescribed outgoing radius and scalar in
Region I, its background cone traces agree with those of the T2 carrier.
The background itself is determined by the standing centre data. -/
theorem rr64b2Sides_matchingBackgroundAgreement
    {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, ∀ uIn ∈ Ico (-U) 0, ∀ V₀ > 0,
    ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog (b0c n))
        (paperLapse n Ωb) (fun p => rb (toUV n p)) (fun p => φb (toUV n p)) →
    ∀ eps ∈ Ioo (0:ℝ) 1,
      let c := b0c n
      let t := uEps eps
      let vEnd := epsilonSeam c Λ eps
      let I := regionIEps uIn t c Λ eps
      ∀ D E : NonCollapsingSolutionData t vEnd eps Λ,
      D.domainEps = I →
      E.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn →
      HasCenterData E.domain (phiCenterLog c) E.OmegaSq E.radius E.phi →
      (∀ v, (t,v) ∈ I → D.radiusEps (t,v) = rb (toUV n (t,v)) ∧
        D.phiEps (t,v) = (1-eps)*φb (toUV n (t,v))) →
      EqOn (fun v => D.radius (t,v)) (fun v => E.radius (t,v)) (Icc t vEnd) ∧
      EqOn (fun v => D.phi (t,v)) (fun v => E.phi (t,v)) (Icc t vEnd) := by
  obtain ⟨U,hU,H⟩ := rr64b2Sides_matchingBackgroundTrace hn hΛ
  refine ⟨U,hU,?_⟩
  intro uIn hu V₀ hV₀ Ωb rb φb hsol hcenter eps he c t vEnd I D E hDE hED hEC hData
  have hE := H uIn hu V₀ hV₀ Ωb rb φb hsol hcenter eps E hED hEC
  have hTr (v : ℝ) (hv : v ∈ Icc t vEnd) :
      D.radiusEps (t,v) = rb (toUV n (t,v)) ∧
        D.phiEps (t,v) = (1-eps)*φb (toUV n (t,v)) :=
    hData v (hDE ▸ D.coneEps v hv)
  refine ⟨?_,?_⟩
  · intro v hv
    exact (D.radius_data v hv).symm.trans ((hTr v hv).1.trans (hE v hv).1.symm)
  · intro v hv
    have h := (D.scalar_data v hv).symm.trans ((hTr v hv).2.trans
      (congrArg ((1-eps)*·) (hE v hv).2.symm))
    exact mul_left_cancel₀ (sub_pos.mpr he.2).ne' h

/-- Graph node RR-64-B2-SIDES (RR-64-B-C23 §2, T2 and B1). The
widened matching-curve witness and the prescribed strip witness induce
the same fields in clipped Region I and the same corrected outgoing
coordinate throughout the negative strip's outgoing range. -/
theorem rr64b2Sides_matchingFieldsAndChart
    {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ e > 0,
    ∀ uIn ∈ Ico (-U) 0, ∀ V₀ > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog (b0c n))
        (paperLapse n Ωb) (fun p => rb (toUV n p)) (fun p => φb (toUV n p)) →
    ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)), uIn ≤ uEps eps →
      let c := b0c n
      let t := uEps eps
      let vEnd := epsilonSeam c Λ eps
      let I := regionIEps uIn t c Λ eps
      ∀ D E : NonCollapsingSolutionData t vEnd eps Λ,
      D.domainEps = I →
      E.domain = regionK (c^2) (curveCoeffEps c Λ 0/4) uIn → E.domainEps = I →
      HasCenterData E.domain (phiCenterLog c) E.OmegaSq E.radius E.phi →
      HasCenterData I (phiCenterLog (cEps c eps)) D.OmegaEpsSq D.radiusEps D.phiEps →
      HasCenterData I (phiCenterLog (cEps c eps)) E.OmegaEpsSq E.radiusEps E.phiEps →
      (∀ v, (t,v) ∈ I → D.radiusEps (t,v) = rb (toUV n (t,v)) ∧
        D.phiEps (t,v) = (1-eps)*φb (toUV n (t,v))) →
      ∀ m > 0,
      let Q := fun v : ℝ => -|v|^(1/(2*m))
      let H := fun (P : NonCollapsingSolutionData t vEnd eps Λ) v =>
        let x := outgoingPowerInverse m (max (Q t) v)
        eps*(2-eps)*Real.log (2*partialV P.domain P.radius (t,x))
      EqOn D.OmegaEpsSq E.OmegaEpsSq I ∧ EqOn D.radiusEps E.radiusEps I ∧
        EqOn D.phiEps E.phiEps I ∧ EqOn (H D) (H E) (Iic (Q vEnd)) ∧
        EqOn (renormalizedV (H D) (Q vEnd)) (renormalizedV (H E) (Q vEnd)) (Iic (Q vEnd)) := by
  obtain ⟨U,hU,HA⟩ := rr64b2Sides_matchingBackgroundAgreement hn hΛ
  let a := ((2*(n:ℝ)-1)/(2*(n:ℝ)))
  let U₀ := min 1 (((2:ℝ)^(33/20:ℝ)*curveCoeffEps (Real.sqrt a) Λ 0)^(-4/7:ℝ))
  let e := min (1/16:ℝ) (1/(16*(1+|Real.log |Λ|/Real.log 4|)))
  have hU₀ : 0 < U₀ := by
    dsimp only [U₀]
    exact lt_min one_pos (Real.rpow_pos_of_pos
      (mul_pos (by positivity) (rrP_curveCoefficient_pos hΛ)) _)
  refine ⟨min U U₀,lt_min hU hU₀,e,by dsimp only [e]; positivity,?_⟩
  intro uIn hu V₀ hV₀ Ωb rb φb hsol hCb eps he hIn c t vEnd I D E hDI hED hEI hEC hDC hEIC
    hData m hm Q H
  have hc : c^2 = a := b0c_sq_eq n hn
  have hu₀ : uIn ∈ Ico (-U₀) 0 := ⟨(neg_le_neg (min_le_right _ _)).trans hu.1,hu.2⟩
  have hu' : uIn ∈ Ico (-U) 0 := ⟨(neg_le_neg (min_le_left _ _)).trans hu.1,hu.2⟩
  have he₀ : eps ∈ Ioc 0 e := ⟨he.1,he.2.le.trans (min_le_left _ _)⟩
  have he₁₆ : eps ≤ 1/16 := he₀.2.trans (min_le_left _ _)
  have he₁ : eps ∈ Ioo (0:ℝ) 1 := ⟨he.1,he₁₆.trans_lt (by norm_num)⟩
  obtain ⟨hc₀,hc₁⟩ := rrP_sourceParameterBounds hn hc
  have hShift := rrP_parameterShifts hc₀ hc₁ he.1.le he₁₆
  have hce : cEps c eps ≠ 0 := sq_pos_iff.mp (by linarith only [hShift.2.2.2.1])
  have hEnd : vEnd < 0 := vCurveEps_neg c Λ eps t hΛ hce (uEps_neg he.1)
  obtain ⟨E',hE'D,hE'I,_,_,_,hO,hr,hφ,hE'C,hder⟩ :=
    RrChainC.rrF1T2_matchingConeCarrier hn hΛ hc hu₀ he₀
      (he.2.trans_le (min_le_right _ _)) E hED hEC
  have hE'IC : HasCenterData E'.domainEps (phiCenterLog (cEps c eps))
      E'.OmegaEpsSq E'.radiusEps E'.phiEps := by
    rwa [hE'I,hEI,hO,hr,hφ]
  obtain ⟨hR,hφb⟩ := HA uIn hu' V₀ hV₀ Ωb rb φb hsol hCb eps he₁ D E'
    hDI hE'D hE'C hData
  obtain ⟨hΩmatch,hRmatch,hφmatch,_,hHmatch,hChart⟩ :=
    RrChainC.rrF1T2_matchingDevelopmentsAgree D E' hΛ he.1 hce hm hIn hDI
      (hE'I.trans hEI) (hDI.symm ▸ hDC) hE'IC hR hφb
  obtain ⟨hH',hChart',_⟩ := RrChainC.rrF1T2_matchingConeChartAgreement E' E hEnd hm hder
  exact ⟨hO ▸ hΩmatch,hr ▸ hRmatch,hφ ▸ hφmatch,hHmatch.trans hH',hChart.trans hChart'⟩

end CriticalCollapse.FrontierW74
