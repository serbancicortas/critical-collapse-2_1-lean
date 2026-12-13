module

public import CriticalCollapse.Proofs.RrChainB.CurveSourceFluxClosed
public import CriticalCollapse.Proofs.RrChainB.CurveDevelopmentAgreement
public import CriticalCollapse.Proofs.RrChainB.CurveGarfinkleChartIdentity

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull NCData Elem Rrx294 MiscBGB RrChainA Ri211 RiEps GammaCe

/-- Graph node RR-64-A (C1–C4), RR-64A-CLOSE §2.3. The three
orders of radius, scalar, and flux bounds and the Garfinkle identities
are simultaneous on one prescribed development and closed chart fibre. -/
theorem rr64A_sourceCurveChartRows {n : ℕ} {L : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) :
    let d := (2*(n:ℝ)-1)/(2*(n:ℝ))
    let uA := ((2:ℝ)^(33/20:ℝ)*curveCoeffEps (Real.sqrt d) L 0)^(-4/7:ℝ)
    ∃ Cr > 0, ∃ Cp > 0, ∃ Cf > 0, ∃ U > 0, ∃ e > 0,
    ∀ c : ℝ, c^2 = d →
    ∀ uIn ∈ Ico (-(min U uA)) (0:ℝ),
    ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
      let a := uEps eps
      let G := regionIEps uIn a c L eps
      let ce := cEps c eps
      let x := ce^2
      let m := 1/(2*(1-x))
      ∃ D : NonCollapsingSolutionData a (epsilonSeam c L eps) eps L,
        D.domain = regionK (c^2) (curveCoeffEps c L 0) uIn ∧ D.domainEps = G ∧
        HasCenterData D.domain (phiCenterLog c) D.OmegaSq D.radius D.phi ∧
        HasCenterData G (phiCenterLog ce) D.OmegaEpsSq D.radiusEps D.phiEps ∧
        (∀ v, (a,v) ∈ G →
          D.radiusEps (a,v) = bgSourceRadius hn hL uIn (a,v) ∧
          D.phiEps (a,v) = (1-eps)*((c/b0c n)*bgSourceScalar hn hL uIn (a,v))) ∧
        ∀ u ∈ Icc uIn a,
          let p := (u,vCurveEps c L eps u)
          let V := -|p.2|^(1/(2*m))
          let J := Icc (-|u|^(1/(2*m))) V
          let R := fun t => D.radiusEps (u,outgoingPowerInverse m t)
          let P := fun t => D.phiEps (u,outgoingPowerInverse m t)
          let Gar := fun t => GarfExact.phi ce (u,outgoingPowerInverse m t)
          let F := fun t => Real.sqrt (R t)*derivWithin P J t
          let W := -V
          let X := |u|
          let μ := 5/2-x/2-x^2
          (|derivWithin R J V| ≤ Cr*W^(2*m-1) ∧
            |iteratedDerivWithin 2 R J V| ≤ Cr*W^(2*m-2) ∧
            |iteratedDerivWithin 3 R J V| ≤ Cr*W^(2*m-3) ∧
            |derivWithin R J V-m*W^(2*m-1)| ≤ Cr*W^(2*m-1)*X^(2-x*(x+1))) ∧
          (|F V| ≤ Cf*W^(m-1) ∧ |derivWithin F J V| ≤ Cf*W^(m-2) ∧
            |iteratedDerivWithin 2 F J V| ≤ Cf*W^(m-3)) ∧
          (Real.sqrt (D.radiusEps p)*|derivWithin (fun t => P t-Gar t) J V| ≤ Cp*W^(m-1)*X^μ ∧
            Real.sqrt (D.radiusEps p)*|iteratedDerivWithin 2 (fun t => P t-Gar t) J V| ≤ Cp*W^(m-2)*X^μ ∧
            Real.sqrt (D.radiusEps p)*|iteratedDerivWithin 3 (fun t => P t-Gar t) J V| ≤ Cp*W^(m-3)*X^μ ∧
            Real.sqrt (D.radiusEps p)*|iteratedDerivWithin 3 (fun t => P t-Gar t) J V| ≤
              Cp*W^(2*m-3)*X^(-1:ℝ)*X^(1/2:ℝ)) ∧
          (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
            |iteratedDerivWithin j P J V| ≤ Cp*X^(-1/2:ℝ)*W^(m-j) ∧
            Real.sqrt (D.radiusEps p)*|iteratedDerivWithin j P J V| ≤ Cp*W^(m-j)) ∧
          ∀ j : ℕ, 0 < j →
            iteratedDerivWithin j Gar J V =
              (-2*ce)*iteratedDerivWithin j
                (fun t => Real.log (1+|t|^m*X^(-1/2:ℝ))) J V := by
  intro d uA
  obtain ⟨Cr,hCr,Ur,hUr,er,her,Hr⟩ := rr64A_sourceCurveRadiusChart hn hL
  obtain ⟨Cp,hCp,Up,hUp,ep,hep,Hp⟩ := rr64A_sourceCurveScalarChartRemainder hn hL
  obtain ⟨Cf,hCf,Uf,hUf,ef,hef,Hf⟩ := rr64A_sourceCurveFluxChart hn hL
  let eP := min (1/16:ℝ) (1/(16*(1+|Real.log |L|/Real.log 4|)))
  let U := min (1:ℝ) (min Ur (min Up Uf))
  let e := min eP (min er (min ep ef))
  refine ⟨Cr,hCr,Cp,hCp,Cf,hCf,U,lt_min zero_lt_one (lt_min hUr (lt_min hUp hUf)),
    e,lt_min (by dsimp [eP]; positivity) (lt_min her (lt_min hep hef)),?_⟩
  intro c hc uIn hu eps he a G ce x m
  have hCut {W : ℝ} (hUW : U ≤ W) : uIn ∈ Ico (-(min W uA)) 0 :=
    ⟨(neg_le_neg (min_le_min_right _ hUW)).trans hu.1,hu.2⟩
  have hEps {E : ℝ} (hEE : e ≤ E) : eps ∈ Ioo 0 (min E (eps1 uIn)) :=
    ⟨he.1,he.2.trans_le (min_le_min_right _ hEE)⟩
  have heP : eps ∈ Ioc 0 eP := ⟨he.1,he.2.le.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hRest : U ≤ min Ur (min Up Uf) := min_le_right _ _
  have heRest : e ≤ min er (min ep ef) := min_le_right _ _
  obtain ⟨Dr,_,hDGr,_,hDatar,hTracer,hRadius⟩ :=
    Hr c hc uIn (hCut (hRest.trans (min_le_left _ _))) eps (hEps (heRest.trans (min_le_left _ _)))
  obtain ⟨Dp,_,hDGp,_,hDatap,hTracep,hScalar⟩ :=
    Hp c hc uIn (hCut (hRest.trans ((min_le_right _ _).trans (min_le_left _ _)))) eps
      (hEps (heRest.trans ((min_le_right _ _).trans (min_le_left _ _))))
  obtain ⟨D,hDB,hDG,hDC,hData,hTrace,hFlux⟩ :=
    Hf c hc uIn (hCut (hRest.trans ((min_le_right _ _).trans (min_le_right _ _)))) eps
      (hEps (heRest.trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hAxis : (a,a) ∈ G := by
    change (uEps eps,a) ∈ regionIEps uIn a c L eps
    rw [← hDG]
    exact D.coneEps a ⟨le_rfl,D.hab.le⟩
  have hIn : uIn ≤ a := hAxis.1
  have ha := uEps_neg he.1
  have hCone v (hv : v ∈ Icc a (epsilonSeam c L eps)) : (a,v) ∈ G :=
    ⟨hIn,le_rfl,hv.1,hv.2⟩
  have hR := rr64A_prescribedCurveAgreement hL ha hIn hDGr hDG
    (hDGr.symm ▸ hDatar) (hDG.symm ▸ hData)
    (fun v hv => (hTracer v (hCone v hv)).1.trans (hTrace v (hCone v hv)).1.symm)
    (fun v hv => (hTracer v (hCone v hv)).2.trans (hTrace v (hCone v hv)).2.symm)
  have hP := rr64A_prescribedCurveAgreement hL ha hIn hDGp hDG
    (hDGp.symm ▸ hDatap) (hDG.symm ▸ hData)
    (fun v hv => (hTracep v (hCone v hv)).1.trans (hTrace v (hCone v hv)).1.symm)
    (fun v hv => (hTracep v (hCone v hv)).2.trans (hTrace v (hCone v hv)).2.symm)
  obtain ⟨hc0,hc1⟩ := rrP_sourceParameterBounds hn hc
  have hPar := rrP_parameterShifts hc0 hc1 he.1.le (heP.2.trans (min_le_left _ _))
  have hce : ce ≠ 0 := sq_pos_iff.mp (by linarith only [hPar.2.2.2.1])
  have hx1 : x < 1 := hPar.2.2.2.2.1.trans_lt hc1
  have hm0 : 0 < m := div_pos one_pos (by linarith only [hx1])
  refine ⟨D,hDB,hDG,hDC,hData,hTrace,?_⟩
  intro u huC p V J R P Gar F W X μ
  let b := vCurveEps c L eps u
  have hu0 := huC.2.trans_lt ha
  have hb0 := vCurveEps_neg c L eps u hL hce hu0
  obtain ⟨hp,hHalf⟩ := (rr64A_sourceCurveCutoff hn hL).2 c hc uIn (hCut (min_le_left _ _)) eps heP u huC
  have hub : u < b := by
    change |b| ≤ |u|/2 at hHalf
    rw [abs_of_neg hb0,abs_of_neg hu0] at hHalf
    linarith only [hHalf,hu0]
  have hA0 : -|u|^(1/(2*m)) < 0 := neg_neg_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr hu0.ne) _)
  have hV0 : V < 0 := neg_neg_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr hb0.ne) _)
  have hV : V ∈ J := by
    refine ⟨?_,le_rfl⟩
    change -|u|^(1/(2*m)) ≤ -|b|^(1/(2*m))
    exact neg_le_neg (Real.rpow_le_rpow (abs_nonneg b) (by
      rw [abs_of_neg hu0,abs_of_neg hb0]
      exact neg_le_neg hub.le) (by positivity))
  have hMap (t : ℝ) (ht : t ∈ J) : (u,outgoingPowerInverse m t) ∈ G := by
    have hT0 := ht.2.trans_lt hV0
    have hMono := (rrF1ChDef_powerInverseGeometry hm0).2.monotoneOn
    have hlo := hMono hA0 hT0 ht.1
    have hhi := hMono hT0 hV0 ht.2
    rw [rrF1ChDef_powerInverse_left hm0 hu0] at hlo
    change outgoingPowerInverse m t ≤ outgoingPowerInverse m (-|b|^(1/(2*m))) at hhi
    rw [rrF1ChDef_powerInverse_left hm0 hb0] at hhi
    exact ⟨huC.1,huC.2,hlo,hhi⟩
  have hREq : EqOn (fun t => Dr.radiusEps (u,outgoingPowerInverse m t)) R J :=
    fun t ht => hR.2.1 (hMap t ht)
  have hPEq : EqOn (fun t => Dp.phiEps (u,outgoingPowerInverse m t)) P J :=
    fun t ht => hP.2.2.1 (hMap t ht)
  have hFEq : EqOn (fun t => Dp.phiEps (u,outgoingPowerInverse m t)-Gar t)
      (fun t => P t-Gar t) J :=
    fun t ht => congrArg (fun w => w-Gar t) (hPEq ht)
  obtain ⟨hr₁,hr₂,hr₃,hr₄⟩ := hRadius u huC
  rw [derivWithin_congr hREq (hREq hV)] at hr₁ hr₄
  rw [iteratedDerivWithin_congr hREq hV] at hr₂ hr₃
  obtain ⟨hp₁,hp₂,hp₃,hpGain,hpSize⟩ := hScalar u huC
  have hVal := hP.2.1 hp
  rw [hVal,derivWithin_congr hFEq (hFEq hV)] at hp₁
  rw [hVal,iteratedDerivWithin_congr hFEq hV] at hp₂ hp₃ hpGain
  refine ⟨⟨hr₁,hr₂,hr₃,hr₄⟩,hFlux u huC,⟨hp₁,hp₂,hp₃,hpGain⟩,?_,?_⟩
  · intro j hj hj'
    obtain ⟨hSize,hWeighted⟩ := hpSize j hj hj'
    rw [iteratedDerivWithin_congr hPEq hV] at hSize
    rw [hVal,iteratedDerivWithin_congr hPEq hV] at hWeighted
    exact ⟨hSize,hWeighted⟩
  · intro j hj
    exact rr64A_garfinkleChartDerivative hu0 hV0 j hj hV

end CriticalCollapse.RrChainB
