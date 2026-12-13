module

public import CriticalCollapse.Proofs.EpsChainB.FirstStripMatchingBackground
public import CriticalCollapse.Proofs.RrChainC.MatchingConeChartAgreement
public import CriticalCollapse.Proofs.RrChainC.MatchingCurveClosed
public import CriticalCollapse.Proofs.LocRi191.RegionPast
public import CriticalCollapse.Proofs.Trans.H4Commuted

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 Geom Ri211 NCData Elem EpsChainB GammaCe RrChainB RrChainC Rrx294 Prio12 LocRi191

/-- Rebase Region I to a later incoming endpoint while keeping the
standing background fixed. A matching source built on the shorter
range has the same lapse there and the same integral-normalized
outgoing coordinate on the entire range through the seam cap. -/
theorem rrF1Ch_rebasedMatchingSource
    {n : ℕ} {Λ uIn u₀ eps m : ℝ}
    (hΛ : Λ < 0) (he : 0 < eps) (hm : 0 < m)
    (hIn : uIn ≤ u₀) (hu₀ : u₀ ≤ uEps eps) (hd : cEps (b0c n) eps ≠ 0)
    {Ωb rb φb Ω r φ : ℝ × ℝ → ℝ} :
    let c := b0c n
    let t := uEps eps
    let vEnd := epsilonSeam c Λ eps
    let I := regionIEps uIn t c Λ eps
    let I₀ := regionIEps u₀ t c Λ eps
    IsDoubleNullSolution 3 Λ (b0D uIn) Ωb rb φb →
    HasCenterData (b0D uIn) (phiCenterLog c) Ωb rb φb →
    IsDoubleNullSolution 3 Λ I Ω r φ →
    HasCenterData I (phiCenterLog (cEps c eps)) Ω r φ →
    (∀ v, (t,v) ∈ I → r (t,v) = rb (t,v) ∧ φ (t,v) = (1-eps)*φb (t,v)) →
    ∀ D E : NonCollapsingSolutionData t vEnd eps Λ,
      D.domainEps = I → EqOn r D.radiusEps I →
      E.domain = regionK (c^2) (curveCoeffEps c Λ 0/4) u₀ →
      E.domainEps = I₀ →
      HasCenterData E.domain (phiCenterLog c) E.OmegaSq E.radius E.phi →
      HasCenterData I₀ (phiCenterLog (cEps c eps)) E.OmegaEpsSq E.radiusEps E.phiEps →
      let Q := fun v : ℝ => -|v|^(1/(2*m))
      let anomaly := fun S : NonCollapsingSolutionData t vEnd eps Λ => fun W =>
        let v := outgoingPowerInverse m (max (Q t) W)
        eps*(2-eps)*Real.log (2*partialV S.domain S.radius (t,v))
      let F := fun S => renormalizedV (anomaly S) (Q vEnd)
      EqOn Ω E.OmegaEpsSq I₀ ∧
      EqOn (anomaly D) (anomaly E) (Iic (Q vEnd)) ∧
      EqOn (F D) (F E) (Iic (Q vEnd)) := by
  intro c t vEnd I I₀ hSolBg hCbg hSol hCentre hTrace D E hD hDR hEB hE hEbg hEC Q anomaly F
  have ht : t < 0 := uEps_neg he
  have hEnd : vEnd < 0 := vCurveEps_neg c Λ eps t hΛ hd ht
  have hBgSub : b0D u₀ ⊆ b0D uIn := fun _ hp => ⟨hIn.trans hp.1, hp.2⟩
  have hBgDiff := uniqueDiffOn_b0D (hu₀.trans_lt ht)
  have hSolBg₀ := Model2.isDoubleNullSolution_mono hSolBg hBgSub hBgDiff
  have hCbg₀ := hasCenterData_restrict (Trans.isDoubleNullSolution_of_le hSolBg (by decide) (by decide)) hCbg hBgSub hBgDiff
  have hSub : I₀ ⊆ I := fun _ hp => ⟨hIn.trans hp.1, hp.2⟩
  have hSolE : IsDoubleNullSolution 3 Λ I₀ E.OmegaEpsSq E.radiusEps E.phiEps :=
    hE ▸ E.solutionEps
  have hSol₀ := Model2.isDoubleNullSolution_mono hSol hSub hSolE.2.1
  have hCentre₀ := hasCenterData_restrict (Trans.isDoubleNullSolution_of_le hSol (by decide) (by decide)) hCentre hSub hSolE.2.1
  have hOnCone (v : ℝ) (hv : v ∈ Icc t vEnd) : (t,v) ∈ I₀ :=
    ⟨hu₀, le_rfl, hv.1, hv.2⟩
  have hBgE := firstStrip_matchingBackgroundTrace hΛ hEnd E hEB hEbg hSolBg₀ hCbg₀
  have hR v (hv : v ∈ Icc t vEnd) : r (t,v) = E.radiusEps (t,v) :=
    (hTrace v (hSub (hOnCone v hv))).1.trans (hBgE v hv).1.symm
  have hφ v (hv : v ∈ Icc t vEnd) : φ (t,v) = E.phiEps (t,v) :=
    (hTrace v (hSub (hOnCone v hv))).2.trans (hBgE v hv).2.1.symm
  have hPos v (hv : v ∈ Icc t vEnd) : 0 < partialV I₀ E.radiusEps (t,v) := by
    rw [← hE, E.dRadius_eq hv]
    exact E.dRadius_pos v hv
  have hFields := rr64A_regionIPrescribedUniqueness hΛ ht hu₀ E.hab
    hSol₀ hSolE hCentre₀ hEC hR hφ hPos
  have hEqR : EqOn (fun v => D.radius (t,v)) (fun v => E.radius (t,v)) (Icc t vEnd) := by
    intro v hv
    calc
      D.radius (t,v) = D.radiusEps (t,v) := (D.radius_data v hv).symm
      _ = r (t,v) := (hDR (hSub (hOnCone v hv))).symm
      _ = E.radiusEps (t,v) := hR v hv
      _ = E.radius (t,v) := E.radius_data v hv
  have hEqDeriv : EqOn (fun v => partialV D.domain D.radius (t,v))
      (fun v => partialV E.domain E.radius (t,v)) (Icc t vEnd) := by
    intro v hv
    have hDd := trace_hasDerivWithinAt D.cone
      (D.solution.2.2.2.1.differentiableOn (by norm_num) _ (D.cone v hv))
    have hEd := trace_hasDerivWithinAt E.cone
      (E.solution.2.2.2.1.differentiableOn (by norm_num) _ (E.cone v hv))
    exact (uniqueDiffOn_Icc D.hab v hv).eq_deriv _ hDd (hEd.congr_of_mem hEqR hv)
  obtain ⟨hAnomaly,hF,_⟩ := rrF1T2_matchingConeChartAgreement D E hEnd hm hEqDeriv
  exact ⟨fun p hp => (hFields p hp).1, hAnomaly, hF⟩

/-- Agreement of two chart and lapse functions on a closed fibre
identifies all their corrected one-dimensional readings. The inverse
functions are taken on that same fibre. -/
theorem rrF1Ch_rebasedFibreAgreement
    {a b v : ℝ} {F G f g : ℝ → ℝ}
    (hab : a ≤ b) (hv : v ∈ Icc a b)
    (hF : ContinuousOn F (Icc a b)) (hMono : StrictMonoOn F (Icc a b))
    (hChart : EqOn F G (Icc a b)) (hField : EqOn f g (Icc a b)) :
    let J := Icc a b
    let K := Icc (F a) (F b)
    let K' := Icc (G a) (G b)
    ∀ j : ℕ, iteratedDerivWithin j (f ∘ Function.invFunOn F J) K (F v) =
      iteratedDerivWithin j (g ∘ Function.invFunOn G J) K' (G v) := by
  intro J K K' j
  have hK : K = K' := by
    dsimp only [K,K']
    rw [hChart (show a ∈ J from ⟨le_rfl,hab⟩),hChart (show b ∈ J from ⟨hab,le_rfl⟩)]
  have hIm : F '' J = K := hF.image_Icc_of_monotoneOn hab hMono.monotoneOn
  have hInjG : InjOn G J := fun x hx y hy h => hMono.injOn hx hy
    ((hChart hx).trans (h.trans (hChart hy).symm))
  have hEq : EqOn (f ∘ Function.invFunOn F J) (g ∘ Function.invFunOn G J) K := by
    intro y hy
    obtain ⟨w, hw, rfl⟩ := hIm.symm ▸ hy
    change f (Function.invFunOn F J (F w)) = g (Function.invFunOn G J (F w))
    rw [hMono.injOn.leftInvOn_invFunOn hw, hChart hw, hInjG.leftInvOn_invFunOn hw]
    exact hField hw
  have hV : F v ∈ K := hIm ▸ mem_image_of_mem F hv
  rw [← hK, ← hChart hv]
  exact iteratedDerivWithin_congr hEq hV

/-- Every sufficiently late matching point lies on a Region I
restriction in the range of the landed matching-curve theorem. The
epsilon parameter and matching point are kept fixed. -/
theorem rrF1Ch_laterIncomingCutoff {U e : ℝ} (hU : 0 < U) (he : 0 < e) :
    ∃ δ > 0, ∀ {uIn eps s : ℝ}, uIn < uEps eps → 0 < eps →
      s ∈ Icc uIn (uEps eps) → |s| ≤ δ →
      ∃ u₀ ∈ Ico (-U) 0, uIn ≤ u₀ ∧ u₀ ≤ s ∧ eps ∈ Ioo 0 (min e (eps1 u₀)) := by
  let δ := min (1/4:ℝ) (min (U/2) (|uEps e|/2))
  have hδ : 0 < δ := lt_min (by norm_num)
    (lt_min (by positivity) (div_pos (abs_pos.mpr (uEps_neg he).ne) (by norm_num)))
  have hδU : δ ≤ U/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδe : δ ≤ |uEps e|/2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ, hδ, ?_⟩
  intro uIn eps s hIn heps hs hSmall
  have ht := uEps_neg heps
  have hs₀ := hs.2.trans_lt ht
  let u₀ := max uIn (-2*δ)
  have hLower : -δ ≤ s := by rw [abs_of_neg hs₀] at hSmall; linarith
  have hNew : u₀ ≤ s := max_le hs.1 (by linarith)
  have hNewt : u₀ < uEps eps := max_lt hIn (by linarith only [hLower, hs.2, hδ])
  have hu₀ : u₀ < 0 := hNewt.trans ht
  have hU₀ : u₀ ∈ Ico (-U) 0 :=
    ⟨(show -U ≤ -2*δ by linarith).trans (le_max_right _ _), hu₀⟩
  have hu₀₁ : -1 < u₀ := (show -1 < -2*δ by linarith only [min_le_left (1/4:ℝ) (min (U/2) (|uEps e|/2))]).trans_le
    (le_max_right _ _)
  have he₁ := (bn01_between_iff hu₀ hu₀₁ heps).mp ⟨hNewt, ht⟩
  have hET : uEps e < uEps eps := by
    rw [abs_of_neg (uEps_neg he)] at hδe
    linarith only [hδe, hLower, hs.2, hδ]
  have he' : eps < e := by
    by_contra! hle
    exact (not_lt_of_ge (bn01_strictAntiOn.antitoneOn he heps hle)) hET
  exact ⟨u₀, hU₀, le_max_left _ _, hNew, heps, lt_min he' he₁⟩

/-- The sharp third-lapse remainder holds on the prescribed source's
matching fibre at all sufficiently late matching points. Advancing the
incoming endpoint for the T2 comparison keeps the fields, perturbation
and chart labels of the original development. -/
theorem rrF1Ch_rebasedThirdFibreBound {n : ℕ} {Λ : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ δ > 0, ∃ C > 0,
    ∀ {uIn eps : ℝ}, uIn < uEps eps → 0 < eps → eps ≤ 1/16 →
      let c := b0c n
      let t := uEps eps
      let vEnd := epsilonSeam c Λ eps
      let m := 1/(2*(1-(cEps c eps)^2))
      let I := regionIEps uIn t c Λ eps
      ∀ {Ωb rb φb Ω r φ : ℝ × ℝ → ℝ},
      IsDoubleNullSolution 3 Λ (b0D uIn) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog c) Ωb rb φb →
      IsDoubleNullSolution 3 Λ I Ω r φ →
      HasCenterData I (phiCenterLog (cEps c eps)) Ω r φ →
      (∀ v, (t,v) ∈ I → r (t,v) = rb (t,v) ∧ φ (t,v) = (1-eps)*φb (t,v)) →
      ∀ D : NonCollapsingSolutionData t vEnd eps Λ,
      D.domainEps = I → EqOn r D.radiusEps I →
      ∀ s ∈ Icc uIn t, |s| ≤ δ →
        let p := vCurveEps c Λ eps s
        let l := if t < p then t else s
        let Q := fun v : ℝ => -|v|^(1/(2*m))
        let V := Q p
        let H₀ := fun v => eps*(2-eps)*Real.log (2*partialV D.domain D.radius (t,v))
        let H := fun W => if Q t < W then H₀ (outgoingPowerInverse m W)
          else H₀ (outgoingPowerInverse m (Q t))
        let χ := renormalizedV H (Q vEnd)
        let J := Icc (Q l) V
        let K := Icc (χ (Q l)) (χ V)
        let f := fun W => Real.log ((2*m*|W|^(2*m-1)*Ω (s,outgoingPowerInverse m W))*Real.exp (-H W))
        let M := fun W => Real.log (1+|W|^m*|s|^(-(1/2):ℝ))
        Q l < V ∧ V ≤ Q vEnd ∧ Q vEnd < 0 ∧
        (∀ W ∈ J, (s,outgoingPowerInverse m W) ∈ I) ∧
        |iteratedDerivWithin 3 (f ∘ Function.invFunOn χ J) K (χ V) -
          Real.exp (-3*H V)*(4*(cEps c eps)^2*iteratedDerivWithin 3 M (Iio 0) V)| ≤
          C*|V|^(m-2)*|s|^(-(1/2):ℝ) := by
  obtain ⟨UT,hUT,eT,heT,C,hC,hT⟩ := rrF1T2_matchingCurveClosed hn hΛ 1 ⟨one_pos,le_rfl⟩
  let R := ((2:ℝ)^(33/20:ℝ)*curveCoeffEps
    (Real.sqrt ((2*(n:ℝ)-1)/(2*(n:ℝ)))) Λ 0)^(-4/7:ℝ)
  let U := min UT (min 1 R)
  let e₁ := min (1/16:ℝ) (1/(16*(1+|Real.log |Λ|/Real.log 4|)))
  let e := min eT e₁
  obtain ⟨δ,hδ,hCut⟩ := rrF1Ch_laterIncomingCutoff
    (show 0 < U from lt_min hUT (lt_min one_pos (rr64A_sourceCurveCutoff hn hΛ).1))
    (show 0 < e from lt_min heT (by dsimp only [e₁]; positivity))
  refine ⟨δ,hδ,C,hC,?_⟩
  intro uIn eps hIn heps he16 c t vEnd m I Ωb rb φb Ω r φ hSolBg hCb hSol hCenter hTrace
    D hDI hDR s hs hSmall p l Q V H₀ H χ J K f M
  obtain ⟨u₀, hu₀, hRebase, hsu₀, hEps⟩ := hCut hIn heps hs hSmall
  have huT : u₀ ∈ Ico (-UT) 0 := ⟨(neg_le_neg (min_le_left _ _)).trans hu₀.1, hu₀.2⟩
  have huG : u₀ ∈ Ico (-(min 1 R)) 0 := ⟨(neg_le_neg (min_le_right _ _)).trans hu₀.1, hu₀.2⟩
  have heT' : eps ∈ Ioo 0 (min eT (eps1 u₀)) :=
    ⟨heps, hEps.2.trans_le (min_le_min (min_le_left _ _) le_rfl)⟩
  have heG : eps ∈ Ioc 0 e₁ := ⟨heps, hEps.2.le.trans ((min_le_left _ _).trans (min_le_right _ _))⟩
  have hs' : s ∈ Icc u₀ t := ⟨hsu₀, hs.2⟩
  have hct := b0c_sq_eq n hn
  obtain ⟨E,hEB,hEI,hECbg,hEC,hJets,_⟩ := hT c hct u₀ huT eps heT'
  obtain ⟨hc₀,hc₁⟩ := RrChainA.rrP_sourceParameterBounds hn hct
  have hShift := rrP_parameterShifts hc₀ hc₁ heps.le he16
  have hd := sq_pos_iff.mp (hShift.2.2.2.1.trans' (by norm_num : (0:ℝ) < 3/4))
  have hm : 0 < m := div_pos one_pos (mul_pos (by norm_num)
    (sub_pos.mpr (hShift.2.2.2.2.1.trans_lt hc₁)))
  obtain ⟨hField,hH,hχ⟩ := rrF1Ch_rebasedMatchingSource hΛ heps hm hRebase
    (hsu₀.trans hs.2) hd hSolBg hCb hSol hCenter hTrace D E hDI hDR hEB hEI hECbg hEC
  obtain ⟨_,hlp,hp0,hpb,hlV,hFibre,_,_,_,_,_⟩ :=
    rrF1T2_matchingCurveSideFibre hn hΛ hct huG heG hs' E hEI
  have hVend : vEnd < 0 := vCurveEps_neg c Λ eps t hΛ hd (uEps_neg heps)
  have hVneg : V < 0 := neg_lt_zero.mpr (Real.rpow_pos_of_pos (abs_pos.mpr hp0.ne) _)
  have hQneg : Q vEnd < 0 :=
    neg_lt_zero.mpr (Real.rpow_pos_of_pos (abs_pos.mpr hVend.ne) _)
  have hQV : V ≤ Q vEnd := by
    apply neg_le_neg
    rw [abs_of_neg hp0, abs_of_neg hVend]
    exact Real.rpow_le_rpow (neg_nonneg.mpr hVend.le) (neg_le_neg hpb) (by positivity)
  have hJneg : J ⊆ Iio 0 := fun _ hW => hW.2.trans_lt hVneg
  have hVJ : V ∈ J := ⟨hlV.le,le_rfl⟩
  have hUJ : UniqueDiffOn ℝ J := uniqueDiffOn_Icc hlV
  have hMapFibre (W : ℝ) (hW : W ∈ J) :
      (s,outgoingPowerInverse m W) ∈ regionIEps u₀ t c Λ eps := by
    have hInvMono := (rrF1ChDef_powerInverseGeometry hm).2.monotoneOn
    have hQl : Q l < 0 := hlV.trans hVneg
    exact hFibre _ ⟨
      rrF1ChDef_powerInverse_left hm (hlp.trans hp0) ▸ hInvMono hQl (hJneg hW) hW.1,
      rrF1ChDef_powerInverse_left hm hp0 ▸ hInvMono (hJneg hW) hVneg hW.2⟩
  have hClip (W : ℝ) : (if Q t < W then W else Q t) = max (Q t) W := by
    by_cases hlt : Q t < W
    · rw [ite_eq_left hlt, max_eq_right hlt.le]
    · rw [ite_eq_right hlt, max_eq_left (le_of_not_gt hlt)]
  let H_E := fun W => if Q t < W then eps*(2-eps)*
      Real.log (2*partialV E.domain E.radius (t,outgoingPowerInverse m W))
    else eps*(2-eps)*Real.log (2*partialV E.domain E.radius (t,outgoingPowerInverse m (Q t)))
  let χ_E := renormalizedV H_E (Q vEnd)
  have hH' : EqOn H H_E (Iic (Q vEnd)) := by
    intro W hW
    have h0 (S : NonCollapsingSolutionData t vEnd eps Λ) :
      (if Q t < W then eps*(2-eps)*Real.log (2*partialV S.domain S.radius (t,outgoingPowerInverse m W))
      else eps*(2-eps)*Real.log (2*partialV S.domain S.radius (t,outgoingPowerInverse m (Q t)))) =
        eps*(2-eps)*Real.log (2*partialV S.domain S.radius (t,outgoingPowerInverse m (max (Q t) W))) := by
      rw [← hClip W]
      split <;> rfl
    dsimp only [H, H₀, H_E]
    rw [h0 D,h0 E]
    exact hH hW
  have hχ' : EqOn χ χ_E (Iic (Q vEnd)) := by
    intro W hW
    unfold χ χ_E renormalizedV
    congr 1
    apply intervalIntegral.integral_congr
    rw [uIcc_of_ge hW]
    exact fun y hy => congrArg Real.exp (hH' hy.2)
  have hJCap : J ⊆ Iic (Q vEnd) := fun _ hW => hW.2.trans hQV
  have hSide : V ≤ Q t ∨ Q t ≤ Q l := by
    by_cases hr : t < p
    · right
      simp only [l, ite_eq_left hr,le_refl]
    · left
      apply neg_le_neg
      rw [abs_of_neg hp0, abs_of_neg (uEps_neg heps)]
      exact Real.rpow_le_rpow (neg_nonneg.mpr (uEps_neg heps).le)
        (neg_le_neg (le_of_not_gt hr)) (by positivity)
  have hRightSmooth : ContDiffOn ℝ 3 H (Icc (Q t) (Q vEnd)) :=
    (rrF1T2_matchingConePowerAnomaly D hVend hm).1
  have hHcont : ContinuousOn H (Icc (min (Q l) (Q t)) (Q vEnd)) := by
    have hConst : ContinuousOn H (Icc (min (Q l) (Q t)) (Q t)) := by
      apply continuousOn_const.congr
      exact fun W hW => ite_eq_right (not_lt_of_ge hW.2)
    rw [← Icc_union_Icc_eq_Icc (min_le_right _ _) (show Q t ≤ Q vEnd from
      neg_le_neg (Real.rpow_le_rpow (abs_nonneg vEnd)
        (by rw [abs_of_neg (uEps_neg heps),abs_of_neg hVend]; exact neg_le_neg D.hab.le)
        (by positivity)))]
    exact hConst.union_of_isClosed hRightSmooth.continuousOn isClosed_Icc isClosed_Icc
  have hj (W : ℝ) (hW : W ∈ J) : HasDerivWithinAt χ (Real.exp (H W)) J W :=
    (rrF1ChDef_hasDerivWithinAt hHcont ⟨(min_le_left _ _).trans hW.1,hJCap hW⟩).mono
      (Icc_subset_Icc (min_le_left _ _) hQV)
  have hHS : ContDiffOn ℝ 2 H J := by
    rcases hSide with hLeft | hRight
    · apply contDiffOn_const.congr
      exact fun W hW => ite_eq_right (not_lt_of_ge (hW.2.trans hLeft))
    · exact (hRightSmooth.of_le (by norm_num)).mono (Icc_subset_Icc hRight hQV)
  have hDiff := rrF1ChDef_subintervalDiffeomorphism hlV 2 hHS hj
  let fE := fun W => Real.log ((2*m*|W|^(2*m-1)*E.OmegaEpsSq
    (s,outgoingPowerInverse m W))*Real.exp (-H_E W))
  have hfEq : EqOn f fE J := by
    intro W hW
    dsimp only [f,fE]
    rw [hField (hMapFibre W hW),hH' (hJCap hW)]
  have hJetsEq := rrF1Ch_rebasedFibreAgreement hlV.le hVJ hDiff.contDiffOn.continuousOn
    hDiff.strictMonoOn (hχ'.mono hJCap) hfEq 3
  have hM : ContDiffOn ℝ (3 : ℕ) M (Iio 0) := by
    have hp (W : ℝ) (hW : W ∈ Iio 0) : ContDiffWithinAt ℝ (3 : ℕ) (fun W => |W|^m) (Iio 0) W := by
      have hW' : W < 0 := hW
      exact ((Real.contDiffAt_rpow_const_of_ne (p := m) (abs_pos.mpr hW'.ne).ne').comp W
        (contDiffAt_id.abs hW'.ne)).contDiffWithinAt
    have hpOn : ContDiffOn ℝ (3 : ℕ) (fun W : ℝ => |W|^m) (Iio 0) := hp
    have hbase : ContDiffOn ℝ (3 : ℕ) (fun W : ℝ => 1+|W|^m*|s|^(-(1/2):ℝ)) (Iio 0) :=
      contDiffOn_const.add (hpOn.mul contDiffOn_const)
    exact hbase.log (fun W _ => (show 0 < 1+|W|^m*|s|^(-(1/2):ℝ) by positivity).ne')
  have hMJet : iteratedDerivWithin 3 M J V = iteratedDerivWithin 3 M (Iio 0) V := by
    simp only [iteratedDerivWithin_eq_iteratedFDerivWithin,
      iteratedFDerivWithin_subset hJneg hUJ isOpen_Iio.uniqueDiffOn hM hVJ]
  refine ⟨hlV,hQV,hQneg,fun W hW => ?_,?_⟩
  · have h := hMapFibre W hW
    exact ⟨hRebase.trans h.1,h.2⟩
  · rw [hJetsEq, hH' hQV, ← hMJet]
    have hTLocal := (hJets s hs').2.2.2.2.1
    simp only [show (-1/2:ℝ) = -(1/2:ℝ) by ring] at hTLocal
    change |iteratedDerivWithin 3 (fE ∘ Function.invFunOn χ_E J)
      (Icc (χ_E (Q l)) (χ_E V)) (χ_E V) -
      Real.exp (-3*H_E V)*(4*(cEps c eps)^2*iteratedDerivWithin 3 M J V)| ≤
      C*|s|^(-(1/2):ℝ)*|V|^(m-2) at hTLocal
    exact hTLocal.trans_eq (by ring)

end CriticalCollapse.Cond
