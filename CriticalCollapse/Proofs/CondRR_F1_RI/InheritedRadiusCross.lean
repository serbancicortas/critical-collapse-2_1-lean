module

public import CriticalCollapse.Proofs.CondRR_F1_RI.FixedRadiusRows
public import CriticalCollapse.Proofs.RrChainE.RegionIConsumerWeights

@[expose] public section

namespace CriticalCollapse.Cond

open Set DoubleNull Elem GammaCe NCData Ri211 RrChainA RrChainB RrChainE Rrx294

set_option autoImplicit false

private theorem radiusScaleAbsorption {U V K d Q : ℝ} (hU : 0 < U) (hV : 0 < V)
    (hU₁ : U ≤ 1) (hK : 0 < K) (hd : 0 ≤ d) (hd₁ : d ≤ 1)
    (hcurve : K*U^(d+2) ≤ V) (hQ₁ : 1 ≤ Q) (hQK : K⁻¹ ≤ Q) :
    U^2*(U/V)^d ≤ Q := by
  have hPower : K^(-d) ≤ Q := by
    rcases le_or_gt 1 K with h | h
    · exact (Real.rpow_le_one_of_one_le_of_nonpos h (neg_nonpos.mpr hd)).trans hQ₁
    · have hh := Real.rpow_le_rpow_of_exponent_ge hK h.le (show (-1:ℝ) ≤ -d by linarith)
      rw [Real.rpow_neg_one] at hh
      exact hh.trans hQK
  have hExponent : 0 ≤ 2-d*(d+1) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hd₁) (show 0 ≤ d+2 by linarith)]
  have hWeight : U^2*(U/V)^d = U^(d+2)*V^(-d) := by
    rw [Real.div_rpow hU.le hV.le,div_eq_mul_inv,← Real.rpow_neg hV.le,
      ← mul_assoc,← Real.rpow_natCast U 2,← Real.rpow_add hU]
    congr 2
    ring
  rw [hWeight]
  exact (rrF1L1_curveAbsorption hU hU₁ hK hd le_rfl hcurve).trans
    ((mul_le_of_le_one_right (Real.rpow_nonneg hK.le _) (Real.rpow_le_one hU.le hU₁ hExponent)).trans hPower)

/-- The two anomaly products in the differentiated outgoing radius
equation fit the source weight on the fixed admissible range. -/
theorem rrF1RI_radiusCrossOnInheritedRange {n : ℕ} {Λ η : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) (hη : η ∈ Ioc (0 : ℝ) 1) :
    let L1 := rrF1L1_source hn hΛ
    let params := rrP_source hn hΛ hη.1
    let cut := params.choose_spec.2.2.choose_spec.2.choose_spec.2.choose_spec.2
    let U := min params.choose L1.choose_spec.2.choose
    let e := min cut.choose L1.choose_spec.2.choose_spec.2.choose
    ∃ K > 0, ∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
    ∀ uIn ∈ Ico (-U) 0, ∀ eps ∈ Ioo (0 : ℝ) (min e (eps1 uIn)),
      let a := uEps eps
      let z := epsilonSeam c Λ eps
      let G := regionIEps uIn a c Λ eps
      let ce := cEps c eps
      ∀ D : NonCollapsingSolutionData a z eps Λ,
        D.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn → D.domainEps = G →
        HasCenterData D.domain (phiCenterLog c) D.OmegaSq D.radius D.phi →
        HasCenterData G (phiCenterLog ce) D.OmegaEpsSq D.radiusEps D.phiEps →
      let V := partialV G
      let B := partialV D.domain
      let r := D.radiusEps
      let h₁ := fun v => if a < v then eps*(2-eps)*(B (B D.radius) (a,v)/B D.radius (a,v)) else 0
      let h₂ := fun v => if a < v then eps*(2-eps)*(B (B (B D.radius)) (a,v)/B D.radius (a,v)-
        (B (B D.radius) (a,v)/B D.radius (a,v))^2) else 0
      ∀ p ∈ G, |V r p*h₂ p.2+V (V r) p*h₁ p.2| ≤
        K*eps*|p.1|^(ce^2+2)*|p.2|^(-ce^2-2) := by
  intro L1 params cut U e
  obtain ⟨_,_,A,hA,_,_,R,hR,H⟩ := rrF1RI_radiusDerivativesOnInheritedRange hn hΛ hη
  obtain ⟨S,hS,HS⟩ := rrF1RI_outgoingRadiusOnInheritedRange hn hΛ hη
  obtain ⟨L,hL,T,hT,HL⟩ := rrF1RI_refinedAnomalyOnInheritedCone hn hΛ hη
  obtain ⟨Klo,hKlo,_,_,HK⟩ := rrP_uniformCurveCoefficient hn hΛ
  let Q := max 1 Klo⁻¹
  have hQ : 0 ≤ Q := zero_le_one.trans (le_max_left _ _)
  let C := T+|Λ/2| *A*R*Q+S*(1+R)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  obtain ⟨K,hK,HC⟩ := rrF1RI_crudeRadiusWeight hn hΛ hL.le hC
  refine ⟨K,hK,?_⟩
  obtain ⟨_,hU₁,_,heCap,_,_⟩ := rrF1RI_inheritedRange hn hΛ hη
  intro c hc uIn hu eps he a z G ce D hDB hDG hdB hdG V B r h₁ h₂ p hp
  have hu₁ : -1 ≤ uIn := (neg_le_neg hU₁).trans hu.1
  have he16 := (he.2.trans_le (min_le_left _ _)).le.trans heCap
  have ha := uEps_neg he.1
  obtain ⟨hx,hx₁⟩ := rrP_sourceParameterBounds hn hc
  have hShift := rrP_parameterShifts hx hx₁ he.1.le he16
  have hce : ce ≠ 0 := sq_pos_iff.mp ((by norm_num : (0:ℝ) < 3/4).trans hShift.2.2.2.1)
  have hd₁ : ce^2 ≤ 1 := hShift.2.2.2.2.1.trans hx₁.le
  have hv := hp.2.2.2.trans_lt (vCurveEps_neg c Λ eps p.1 hΛ hce (hp.2.1.trans_lt ha))
  have hUpos := abs_pos.mpr (hp.2.1.trans_lt ha).ne
  have hVpos := abs_pos.mpr hv.ne
  let X := |p.1|/|p.2|
  have hSize : |p.1| ≤ 1 := by rw [abs_of_neg (hp.2.1.trans_lt ha)]; linarith only [hu₁,hp.1]
  have hCurve : curveCoeffEps c Λ eps*|p.1|^(ce^2+2) ≤ |p.2| := by
    have hh := hp.2.2.2
    rw [rrP_curveFormula hce] at hh
    simpa only [abs_of_neg hv, le_neg] using hh
  have hScale : |p.1|^2*X^(ce^2) ≤ Q := radiusScaleAbsorption hUpos hVpos hSize
    (rrP_curveCoefficient_pos hΛ) (sq_nonneg ce) hd₁ hCurve (le_max_left _ _)
    ((inv_le_inv₀ (rrP_curveCoefficient_pos hΛ) hKlo).2 (HK c eps hc he.1.le he16).1 |>.trans
      (le_max_right _ _))
  by_cases hAp : a < p.2
  · have hvI := (rrP_outgoingTransportSegment hΛ hce ha hp hAp.le).1
    have hCo := HL c hc uIn hu eps he D hDB hDG hdB hdG p.2 hvI
    have hs : IsDoubleNullSolution 3 Λ G D.OmegaEpsSq r D.phiEps := hDG ▸ D.solutionEps
    have hBase := H c hc uIn hu eps he D hDB hDG hdB hdG
    have hHor (s : ℝ) (hs' : s ∈ Icc p.1 a) : (s,p.2) ∈ G :=
      rr63Dc2I2_triangleInRegion hce ha hp ⟨hs'.1,hs'.2,hs'.2.trans hAp.le,le_rfl⟩
    have hBound (s : ℝ) (hs' : s ∈ Ioo p.1 a) :
        |partialU G (V r) (s,p.2)| ≤ |Λ/2| *A*R*|p.1| *X^(ce^2) := by
      have hq := hHor s ⟨hs'.1.le,hs'.2.le⟩
      have hEq : partialU G (V r) (s,p.2) = (Λ/2)*D.OmegaEpsSq (s,p.2)*r (s,p.2) := by
        linear_combination (hs.2.2.2.2.2.2 (s,p.2) hq).2.1/2
      have hsu : |s| ≤ |p.1| := by
        rw [abs_of_neg (hs'.2.trans ha),abs_of_neg (hp.2.1.trans_lt ha)]
        exact neg_le_neg hs'.1.le
      obtain ⟨_,_,hO,_,_,hr,_⟩ := hBase _ hq
      have hO' := hO.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_right hsu hVpos.le) (sq_nonneg ce)) hA.le)
      have hr' := hr.trans (mul_le_mul_of_nonneg_left hsu hR.le)
      rw [hEq,abs_mul,abs_mul,abs_of_pos (hs.2.2.2.2.2.1 _ hq),abs_of_nonneg (hdG.1 _ hq).1]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hO' (abs_nonneg _)) hr'
        (hdG.1 _ hq).1 (by positivity)).trans_eq (by ring)
    have hInt := rrF1RI_horizontalChange
      ((contDiffOn_partialV (n := 1) (hs.2.2.2.1.of_le (by norm_num)) hs.2.1).differentiableOn one_ne_zero)
      hp.2.1 hHor hBound
    have hEnd := (rrF1RI_coneRadiusJets D hvI).1
    change partialV D.domainEps r (a,p.2) = B D.radius (a,p.2) at hEnd
    rw [hDG] at hEnd
    change V r (a,p.2) = B D.radius (a,p.2) at hEnd
    have hEnd' : |V r (a,p.2)| ≤ T := by
      have hPos : 0 < B D.radius (a,p.2) := D.dRadius_pos _ hvI
      rw [hEnd,abs_of_pos hPos]
      exact hCo.1
    have hLength : a-p.1 ≤ |p.1| := by rw [abs_of_neg (hp.2.1.trans_lt ha)]; linarith only [ha]
    have hR₁ : |V r p| ≤ C := by
      have hTri := abs_add_le (V r p-V r (a,p.2)) (V r (a,p.2))
      rw [sub_add_cancel] at hTri
      calc
        _ ≤ (a-p.1)*(|Λ/2| *A*R*|p.1| *X^(ce^2))+T := hTri.trans (add_le_add hInt hEnd')
        _ ≤ |p.1| *(|Λ/2| *A*R*|p.1| *X^(ce^2))+T :=
          add_le_add (mul_le_mul_of_nonneg_right hLength (by positivity)) le_rfl
        _ = |Λ/2| *A*R*(|p.1|^2*X^(ce^2))+T := by ring
        _ ≤ |Λ/2| *A*R*Q+T := add_le_add (mul_le_mul_of_nonneg_left hScale (by positivity)) le_rfl
        _ ≤ C := by dsimp only [C]; linarith only [show 0 ≤ S*(1+R) by positivity]
    have hR₂ : |V (V r) p| ≤ S*r p*X^(ce^2+1) :=
      (HS c hc uIn hu eps he D hDB hDG hdB hdG p hp).1
    have hScaleR : r p/(1+R) ≤ |p.1| :=
      (div_le_iff₀ (by positivity)).2 ((hBase p hp).2.2.2.2.2.1.trans (by
        have hn := abs_nonneg p.1
        nlinarith only [hn]))
    have hCoeff : S*(1+R) ≤ C := by dsimp only [C]; linarith only [hT,show 0 ≤ |Λ/2| *A*R*Q by positivity]
    have hR₂' : |V (V r) p| ≤ C*(r p/(1+R))*X^(ce^2+1) := by
      refine hR₂.trans ?_
      calc
        _ = S*(1+R)*(r p/(1+R))*X^(ce^2+1) := by field_simp [show (1:ℝ)+R ≠ 0 by positivity]
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCoeff
          (div_nonneg (hdG.1 p hp).1 (by positivity))) (by positivity)
    have hAnom : |h₁ p.2| ≤ L*eps*|a|^(c^2+2)*|p.2|^(-c^2-1) ∧
                 |h₂ p.2| ≤ L*eps*|a|^(c^2+2)*|p.2|^(-c^2-2) := by
      dsimp only [h₁,h₂]
      rw [ite_eq_left hAp,ite_eq_left hAp]
      exact ⟨(hCo.2 hAp).1,(hCo.2 hAp).2.1⟩
    exact HC c eps uIn hc he.1 he16 hu₁ p hp (r p/(1+R)) (V r p) (V (V r) p)
      (h₁ p.2) (h₂ p.2) hScaleR hR₁ hR₂' hAnom.1 hAnom.2
  · simp only [h₁,h₂,ite_eq_right hAp,mul_zero,add_zero,abs_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg hK.le he.1.le) (Real.rpow_nonneg (abs_nonneg _) _))
      (Real.rpow_nonneg (abs_nonneg _) _)

end CriticalCollapse.Cond
