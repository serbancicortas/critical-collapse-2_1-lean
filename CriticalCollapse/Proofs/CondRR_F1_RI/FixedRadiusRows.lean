module

public import CriticalCollapse.Proofs.CondRR_F1_RI.ConeJetBounds
public import CriticalCollapse.Proofs.CondRR_F1_RI.InheritedConeBounds
public import CriticalCollapse.Proofs.CondRR_F1_RI.InheritedRadius
public import CriticalCollapse.Proofs.CondRR_F1_RI.RadiusTransport

@[expose] public section

namespace CriticalCollapse.Cond

open Set Filter DoubleNull Elem GarfExact GammaCe NCData Ri211 RiEps RrChainA RrChainB Rrx294

set_option autoImplicit false

private theorem regionICentreUniqueDiff {uIn a c Λ eps t : ℝ} (hIn : uIn < a)
    (ha : a < 0) (hΛ : Λ < 0) (hce : cEps c eps ≠ 0)
    (hTop : a < vCurveEps c Λ eps a)
    (ht : (t,t) ∈ regionIEps uIn a c Λ eps) :
    UniqueDiffWithinAt ℝ {s : ℝ | (s,s) ∈ regionIEps uIn a c Λ eps} t := by
  have ht₁ : t ≤ a := ht.2.1
  rcases ht₁.eq_or_lt with hta | hta
  · subst t
    have hCurve : ContinuousAt (vCurveEps c Λ eps) a := by
      unfold vCurveEps
      exact continuousAt_const.mul (continuous_abs.continuousAt.rpow continuousAt_const
        (Or.inl (abs_pos.mpr ha.ne).ne'))
    have huNear : ∀ᶠ s in nhds a, uIn < s := Ioi_mem_nhds hIn
    have hNear : {s : ℝ | uIn < s ∧ s < vCurveEps c Λ eps s} ∈ nhds a :=
      huNear.and (continuousAt_id.eventually_lt hCurve hTop)
    exact ((uniqueDiffWithinAt_Iic a).inter hNear).mono fun s hs =>
      ⟨hs.2.1.le,hs.1,le_rfl,hs.2.2.le⟩
  · let K := curveCoeffEps c Λ eps
    let d := (cEps c eps)^2
    have hK : 0 < K := rrP_curveCoefficient_pos hΛ
    have ht₀ := hta.trans ha
    have hPow (s : ℝ) (hs : s < 0) :
        (s ≤ vCurveEps c Λ eps s) ↔ K*|s|^(d+1) ≤ 1 := by
      rw [rrP_curveFormula hce]
      change (s ≤ -(K*|s|^(d+2))) ↔ _
      rw [← neg_le_neg_iff,neg_neg,← abs_of_neg hs,
        show d+2 = (d+1)+1 by ring,Real.rpow_add_one (abs_pos.mpr hs.ne).ne',← mul_assoc]
      constructor
      · intro h
        exact le_of_mul_le_mul_right (h.trans_eq (one_mul _).symm) (abs_pos.mpr hs.ne)
      · intro h
        simpa only [one_mul] using mul_le_mul_of_nonneg_right h (abs_nonneg s)
    refine (uniqueDiffOn_Icc hta t ⟨le_rfl,hta.le⟩).mono ?_
    intro s hs
    have hs₀ := hs.2.trans_lt ha
    have habs : |s| ≤ |t| := by
      rw [abs_of_neg hs₀,abs_of_neg ht₀]
      exact neg_le_neg hs.1
    exact ⟨ht.1.trans hs.1,hs.2,le_rfl,(hPow s hs₀).2
      ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg s) habs
        (by dsimp [d]; positivity)) hK.le).trans ((hPow t ht₀).1 ht.2.2.2))⟩

private theorem radiusWeightShift {x d X eps : ℝ} (hX : 1 ≤ X)
    (hs : x-d ≤ 2*eps) (hLog : eps*Real.log X ≤ 4*Real.log 2) (k : ℝ) :
    X^(x+k) ≤ Real.exp (8*Real.log 2)*X^(d+k) := by
  have hX₀ := zero_lt_one.trans_le hX
  have hl : 0 ≤ Real.log X := Real.log_nonneg hX
  have hExp : (x-d)*Real.log X ≤ 8*Real.log 2 := by
    have h := mul_le_mul_of_nonneg_right hs hl
    linarith only [h,hLog]
  calc
    _ = X^(x-d)*X^(d+k) := by rw [← Real.rpow_add hX₀]; congr 1; ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hX₀.le _)
      rw [Real.rpow_def_of_pos hX₀,mul_comm (Real.log X)]
      exact Real.exp_le_exp.mpr hExp

/-- The two outgoing radius rows use the characteristic data above the
cone vertex and the centre data below it, at the fixed RR-P and RR-F1-L1 cutoffs. -/
theorem rrF1RI_outgoingRadiusOnInheritedRange {n : ℕ} {Λ η : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) (hη : η ∈ Ioc (0 : ℝ) 1) :
    let L1 := rrF1L1_source hn hΛ
    let params := rrP_source hn hΛ hη.1
    let cut := params.choose_spec.2.2.choose_spec.2.choose_spec.2.choose_spec.2
    let U := min params.choose L1.choose_spec.2.choose
    let e := min cut.choose L1.choose_spec.2.choose_spec.2.choose
    ∃ C > 0, ∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
    ∀ uIn ∈ Ico (-U) 0, ∀ eps ∈ Ioo (0 : ℝ) (min e (eps1 uIn)),
      let a := uEps eps
      let z := epsilonSeam c Λ eps
      let G := regionIEps uIn a c Λ eps
      let ce := cEps c eps
      ∀ D : NonCollapsingSolutionData a z eps Λ,
        D.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn → D.domainEps = G →
        HasCenterData D.domain (phiCenterLog c) D.OmegaSq D.radius D.phi →
        HasCenterData G (phiCenterLog ce) D.OmegaEpsSq D.radiusEps D.phiEps →
        ∀ p ∈ G,
          |partialV G (partialV G D.radiusEps) p| ≤ C*D.radiusEps p*(|p.1|/|p.2|)^(ce^2+1) ∧
          |partialV G (partialV G (partialV G D.radiusEps)) p| ≤
            C*|p.1|^(ce^2+2)*|p.2|^(-ce^2-2) := by
  intro L1 params cut U e
  obtain ⟨C,hC,A,hA,B,hB,R,hR,H⟩ := rrF1RI_radiusDerivativesOnInheritedRange hn hΛ hη
  obtain ⟨L,hL,A₀,hA₀,H₀⟩ := rrF1RI_refinedAnomalyOnInheritedCone hn hΛ hη
  let M := L1.choose
  have hM : 0 ≤ M := L1.choose_spec.1.le
  let J := A₀*L*(1+M)
  let E := Real.exp (8*Real.log 2)
  let C₂ := 2*((2*A₀*L+8*J)*E+C)
  let T := |Λ/2| *(R^2+A*B+A*C₂*R)
  let C₃ := J*E+|Λ|/4+T
  let K := C₂+C₃
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hE : 0 ≤ E := Real.exp_nonneg _
  have hC₂ : 0 < C₂ := by dsimp [C₂]; positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hC₃ : 0 ≤ C₃ := by dsimp [C₃]; positivity
  refine ⟨K,by dsimp only [K]; positivity,?_⟩
  obtain ⟨_,hU₁,_,heCap,_,hNum⟩ := rrF1RI_inheritedRange hn hΛ hη
  intro c hc uIn hu eps he a z G ce D hDB hDG hdB hdG
  let Ω := D.OmegaEpsSq
  let r := D.radiusEps
  let φ := D.phiEps
  let V := partialV G
  let d := ce^2
  have hu₁ : -1 ≤ uIn := (neg_le_neg hU₁).trans hu.1
  have he' := he.2.trans_le (min_le_left _ _)
  have he16 := he'.le.trans heCap
  have he₁ : eps ≤ 1 := he16.trans (by norm_num)
  have ha := uEps_neg he.1
  have hIn := rrF1RI_beforeEpsilonEnd hu₁ hu.2 he.1 (he.2.trans_le (min_le_right _ _))
  obtain ⟨_,hx₁⟩ := rrP_sourceParameterBounds hn hc
  have hShift := rrP_parameterShifts (rrP_sourceParameterBounds hn hc).1 hx₁ he.1.le he16
  have hce : ce ≠ 0 := sq_pos_iff.mp ((by norm_num : (0:ℝ) < 3/4).trans hShift.2.2.2.1)
  have hd₁ : d ≤ 1 := hShift.2.2.2.2.1.trans hx₁.le
  have hd : 0 ≤ d := sq_nonneg ce
  have hz : z < 0 := vCurveEps_neg c Λ eps a hΛ hce ha
  have hcl : G ⊆ closure (interior G) := regionI_subset_closure_interior hIn ha hΛ hce D.hab
  have hs : IsDoubleNullSolution 3 Λ G Ω r φ := hDG ▸ D.solutionEps
  have hS₂ := LocRi191.gtContU_solution_two hs
  have hRlower : ∀ p ∈ G, (p.2-p.1)/2 ≤ r p := by
    have h := epsilon_radiusLower_from_sourceData hΛ.le (rrP_curveCoefficient_pos hΛ) hce ha D
      hDB hDG rfl hdB (hDG.symm ▸ hdG)
    rw [hDG] at h
    exact fun p hp => (h p hp).2
  have hBase := H c hc uIn hu eps he D hDB hDG hdB hdG
  have hCone := H₀ c hc uIn hu eps he D hDB hDG hdB hdG
  have hVertex : (a,a) ∈ G := hDG ▸ D.coneEps a ⟨le_rfl,D.hab.le⟩
  have hZero := (r63b4_radiusSecondCentre hS₂ hdG hVertex).2
  have hJets (t : ℝ) (ht : t ∈ Icc a z) :
      V (V r) (a,t) = partialV D.domain (partialV D.domain D.radius) (a,t) ∧
      V (V (V r)) (a,t) =
        partialV D.domain (partialV D.domain (partialV D.domain D.radius)) (a,t) := by
    have hh := (rrF1RI_coneRadiusJets D ht).2
    change partialV D.domainEps (partialV D.domainEps D.radiusEps) (a,t) = _ ∧
      partialV D.domainEps (partialV D.domainEps (partialV D.domainEps D.radiusEps)) (a,t) = _ at hh
    rw [hDG] at hh
    exact hh
  have hEndpoints := rrF1RI_coneJetBounds (x := c^2) (C := L) (A := A₀) (M := M) D hz he.1 he₁
    (sq_nonneg c) hx₁.le hL.le hA₀.le hM ((hJets a ⟨le_rfl,D.hab.le⟩).1.symm.trans hZero)
    (fun t ht => ⟨(hCone t ⟨ht.1.le,ht.2⟩).1,(hCone t ⟨ht.1.le,ht.2⟩).2 ht.1⟩)
  have hNeg (p : ℝ × ℝ) (hp : p ∈ G) : p.2 < 0 :=
    hp.2.2.2.trans_lt (vCurveEps_neg c Λ eps p.1 hΛ hce (hp.2.1.trans_lt ha))
  have hHor {p : ℝ × ℝ} (hp : p ∈ G) (t : ℝ) (ht : t ∈ Icc p.1 (min a p.2)) :
      (t,p.2) ∈ G :=
    rr63Dc2I2_triangleInRegion hce ha hp
      ⟨ht.1,ht.2.trans (min_le_left _ _),ht.2.trans (min_le_right _ _),le_rfl⟩
  have hShiftCone (p : ℝ × ℝ) (hp : p ∈ G) (hAp : a < p.2) (k : ℝ) (hk : 0 ≤ d+k) :
      (|a|/|p.2|)^(c^2+k) ≤ E*(|p.1|/|p.2|)^(d+k) := by
    have hpA := hHor hp a ⟨hp.2.1,le_min le_rfl hAp.le⟩
    have hv := hNeg p hp
    have hV := abs_pos.mpr hv.ne
    have hAv : |p.2| ≤ |a| := by rw [abs_of_neg hv,abs_of_neg ha]; exact neg_le_neg hAp.le
    have hAu : |a| ≤ |p.1| := by rw [abs_of_neg ha,abs_of_neg (hp.2.1.trans_lt ha)]; exact neg_le_neg hp.2.1
    refine (radiusWeightShift ((one_le_div hV).2 hAv) hShift.2.2.1
      ((hNum c eps hc he.1 he'.le).2 uIn hu (a,p.2) hpA) k).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_right hAu hV.le) hk) hE
  have hSecond (p : ℝ × ℝ) (hp : p ∈ G) :
      |V (V r) p| ≤ C₂*r p*(|p.1|/|p.2|)^(d+1) := by
    by_cases ht : p.2 ≤ a
    · refine ((hBase p hp).2.1 ht).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by dsimp only [C₂]; nlinarith only [show 0 ≤ (2*A₀*L+8*J)*E by positivity])
        (hdG.1 p hp).1) (by positivity)
    · have hAp := lt_of_not_ge ht
      have hv : p.2 ∈ Ioc a z := ⟨hAp,(rrP_outgoingTransportSegment hΛ hce ha hp hAp.le).1.2⟩
      have hjet := (hEndpoints p.2 hv).1
      rw [← (hJets p.2 ⟨hv.1.le,hv.2⟩).1,
        show 8*A₀*L*(1+M) = 8*J by dsimp only [J]; ring] at hjet
      have hCoefA : 0 ≤ (2*A₀*L+8*J)*(p.2-a) :=
        mul_nonneg (by positivity) (sub_nonneg.mpr hAp.le)
      have hTr := r63b4_outgoingRadiusSecondTransport (d := d) hs.2.1
        (hs.2.2.2.1.of_le (by norm_num)) hp.2.1 hAp.le (hNeg p hp) (by positivity) hC.le
        (fun t ht' => hHor hp t (by simpa only [min_eq_left hAp.le] using ht'))
        (fun t ht' => (hBase _ (hHor hp t (by
          simpa only [min_eq_left hAp.le] using (show t ∈ Icc p.1 a from ⟨ht'.1.le,ht'.2.le⟩)))).1)
      have hGap := hRlower p hp
      calc
        _ ≤ |V (V r) (a,p.2)|+C*(p.2-p.1)*(|p.1|/|p.2|)^(d+1) := hTr
        _ ≤ (2*A₀*L+8*J)*(p.2-a)*(E*(|p.1|/|p.2|)^(d+1))+
            C*(p.2-p.1)*(|p.1|/|p.2|)^(d+1) :=
          add_le_add (hjet.trans (mul_le_mul_of_nonneg_left (hShiftCone p hp hAp 1 (by positivity))
            hCoefA)) le_rfl
        _ ≤ (2*A₀*L+8*J)*(p.2-p.1)*(E*(|p.1|/|p.2|)^(d+1))+
            C*(p.2-p.1)*(|p.1|/|p.2|)^(d+1) := by
          gcongr
          exact hp.2.1
        _ = ((2*A₀*L+8*J)*E+C)*(p.2-p.1)*(|p.1|/|p.2|)^(d+1) := by ring
        _ ≤ C₂*r p*(|p.1|/|p.2|)^(d+1) :=
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (show p.2-p.1 ≤ 2*r p by linarith only [hGap]) (by positivity)) (by positivity)).trans_eq
            (by dsimp only [C₂]; ring)
  intro p hp
  have hv := hNeg p hp
  have hV := abs_pos.mpr hv.ne
  have hp₀ := hp.2.2.1.trans_lt hv
  have hUP := abs_pos.mpr hp₀.ne
  let X := |p.1|/|p.2|
  have hX : 0 < X := div_pos hUP hV
  have hX₁ : 1 ≤ X := (one_le_div hV).2 (by
    rw [abs_of_neg hv,abs_of_neg hp₀]
    exact neg_le_neg hp.2.2.1)
  have hr := (hdG.1 p hp).1
  refine ⟨(hSecond p hp).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₃) hr) (by positivity)),?_⟩
  let b := min a p.2
  have hpb : p.1 ≤ b := le_min hp.2.1 hp.2.2.1
  have hbNeg := (min_le_right a p.2).trans_lt hv
  have hJet3 : ContDiffOn ℝ 1 (V (V (V r))) G :=
    contDiffOn_partialV (n := 1)
      (contDiffOn_partialV (n := 2) (contDiffOn_partialV (n := 3) hs.2.2.2.1 hs.2.1) hs.2.1) hs.2.1
  have hInt := rrF1RI_horizontalChange (hJet3.differentiableOn one_ne_zero) hpb (hHor hp)
    (M := T*X^(d+1)/|p.2|) (by
      intro s hs'
      have hsI : s ∈ Icc p.1 b := ⟨hs'.1.le,hs'.2.le⟩
      have hq := hHor hp s hsI
      have hsu : |s| ≤ |p.1| := by
        rw [abs_of_neg (hs'.2.trans hbNeg),abs_of_neg hp₀]
        exact neg_le_neg hs'.1.le
      have hs₁ : |s| ≤ 1 := by
        rw [abs_of_neg (hs'.2.trans hbNeg)]
        linarith only [hu₁,hq.1]
      obtain ⟨_,_,hΩ,hΩv,hΩvv,hrU,hrv⟩ := hBase (s,p.2) hq
      have hBnd := rrF1RI_mixedFourthRadius hs hcl hd₁ hA.le hB.le hC₂.le hR.le hq
        hq.2.2.1 hv hs₁ (hdG.1 _ hq).1 hrU hrv (hSecond _ hq) hΩ hΩv hΩvv
      refine hBnd.trans ?_
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
        (by positivity) (div_le_div_of_nonneg_right hsu hV.le) (by positivity)) hT) hV.le)
  have hInt' : |V (V (V r)) p-V (V (V r)) (b,p.2)| ≤ T*X^(d+2) := by
    refine hInt.trans ?_
    have hLength : b-p.1 ≤ |p.1| := by rw [abs_of_neg hp₀]; linarith only [hbNeg]
    calc
      _ ≤ |p.1| *(T*X^(d+1)/|p.2|) := mul_le_mul_of_nonneg_right hLength (by positivity)
      _ = T*(X^(d+1)*X) := by
        change |p.1| *(T*X^(d+1)/|p.2|) = T*(X^(d+1)*(|p.1|/|p.2|))
        ring
      _ = T*X^(d+2) := by
        rw [← Real.rpow_add_one hX.ne',show d+1+1=d+2 by ring]
  have hEnd : |V (V (V r)) (b,p.2)| ≤ (J*E+|Λ|/4)*X^(d+2) := by
    by_cases hpA : p.2 ≤ a
    · have hb : b = p.2 := min_eq_right hpA
      have hDiag := hHor hp b ⟨hpb,le_rfl⟩
      rw [hb] at hDiag ⊢
      have hEq : V (V (V r)) (p.2,p.2) = -Λ/4 :=
        rrF1RI_centreThirdRadius hs hcl hdG hDiag (regionICentreUniqueDiff hIn ha hΛ hce D.hab hDiag)
      rw [hEq,abs_div,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
      have h₁ : 1 ≤ X^(d+2) := Real.one_le_rpow hX₁ (by positivity)
      exact (le_add_of_nonneg_left (mul_nonneg hJ hE)).trans
        (le_mul_of_one_le_right (by positivity) h₁)
    · have hAp := lt_of_not_ge hpA
      have hvI : p.2 ∈ Ioc a z := ⟨hAp,(rrP_outgoingTransportSegment hΛ hce ha hp hAp.le).1.2⟩
      rw [show b = a from min_eq_left hAp.le,(hJets p.2 ⟨hvI.1.le,hvI.2⟩).2]
      exact (hEndpoints p.2 hvI).2.trans
        ((mul_le_mul_of_nonneg_left (hShiftCone p hp hAp 2 (by positivity)) hJ).trans_eq (by ring) |>.trans
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)))
  have hTri := abs_add_le (V (V (V r)) p-V (V (V r)) (b,p.2)) (V (V (V r)) (b,p.2))
  rw [sub_add_cancel] at hTri
  have hThird := hTri.trans ((add_le_add hInt' hEnd).trans_eq (show
    T*X^(d+2)+(J*E+|Λ|/4)*X^(d+2) = C₃*X^(d+2) by dsimp only [C₃]; ring))
  have hPow : X^(d+2) = |p.1|^(d+2)*|p.2|^(-d-2) := by
    dsimp only [X]
    rw [show -d-2 = -(d+2) by ring,Real.div_rpow hUP.le hV.le,Real.rpow_neg hV.le]
    ring
  exact hThird.trans ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₂.le)
    (Real.rpow_nonneg hX.le _)).trans_eq (by
      change K*X^(d+2) = K*|p.1|^(d+2)*|p.2|^(-d-2)
      rw [hPow,mul_assoc]))

end CriticalCollapse.Cond
