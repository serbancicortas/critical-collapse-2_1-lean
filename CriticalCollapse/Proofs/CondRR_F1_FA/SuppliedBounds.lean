module

public import CriticalCollapse.Proofs.CondRR_F1_FA.Agreement
public import CriticalCollapse.Proofs.CondRR_F1_FA.Weights
public import CriticalCollapse.Proofs.Skel.RR_64_B
public import CriticalCollapse.Proofs.FrontierSIDES.Source
public import CriticalCollapse.Proofs.EpsChainB.FirstStripPastCover
public import CriticalCollapse.Proofs.EpsChainB.FirstStripContinuationBoundary
public import CriticalCollapse.Proofs.EpsChainB.FirstStripPowerTransfer
public import CriticalCollapse.Proofs.RrChainE.FirstStripExponentMargins
public import CriticalCollapse.Proofs.RrChainC.MatchingConeChartAgreement

@[expose] public section

namespace CriticalCollapse.Cond

open Set Elem Geom NCData B0 B0x287 DoubleNull Gcc258 Ri211 LocRi191
  GammaCe RrChainA RrChainB RrChainC EpsChainB Rrx294

set_option autoImplicit false

/-- Transfer the predecessor's strip bounds to the fields supplied to
F-A, with the actual anomaly and radius trace of those fields. -/
theorem rrF1FA_supplied_bounds (hB : Skel.RR_64_B)
    {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ U > 0, U ≤ 1/2 ∧ ∃ e > 0, e ≤ 1/(200*(n:ℝ)^2) ∧
    ∃ lo > 0, ∃ hi > 0, ∃ C > 0, ∃ J₀ > 0, ∃ C₂ > 0,
    ∀ uIn ∈ Ico (-U) 0, ∀ V₀ > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog (b0c n))
        (paperLapse n Ωb) (fun p => rb (toUV n p)) (fun p => φb (toUV n p)) →
    ∀ eps ∈ Ioo 0 (min e (eps1 uIn)),
      let c := b0c n
      let t := uEps eps
      let d := cEps c eps
      let a := d^2
      let b := 1-a
      let m := firstStripIndex c eps
      let β := 2-alphaEps c eps
      let K := (curveCoeffEps c Λ eps)^b
      let I := regionIEps uIn t c Λ eps
      let S := firstStrip c Λ uIn eps
      let vEnd := epsilonSeam c Λ eps
      let Vend := firstStripPowerV c eps vEnd
      let σ := firstStripPowerV c eps t
      let F := fun p : ℝ × ℝ => (p.1,negativePowerChart b p.2)
      let T := F '' S
      let w := fun q : ℝ × ℝ => (q.1,negativePowerChart b⁻¹ q.2)
      ∀ (Ω r φ : ℝ × ℝ → ℝ) (s : NonCollapsingSolutionData t vEnd eps Λ),
        s.domainEps = I →
        EqOn Ω s.OmegaEpsSq I → EqOn r s.radiusEps I → EqOn φ s.phiEps I →
        IsDoubleNullSolution 2 Λ (I ∪ S) Ω r φ →
        IsDoubleNullSolution 3 Λ S Ω r φ →
        HasCenterData I (phiCenterLog d) Ω r φ →
        (∀ v, (t,v) ∈ I → r (t,v) = rb (toUV n (t,v)) ∧
          φ (t,v) = (1-eps)*φb (toUV n (t,v))) →
        let H := fun W =>
          let v := outgoingPowerInverse m (max σ W)
          eps*(2-eps)*Real.log (2*partialV s.domain s.radius (t,v))
        let R := r ∘ w
        let P := φ ∘ w
        let L := fun q => Ω (w q)/(b*(-(w q).2)^(b-1))
        ∀ z < σ,
          let J := Icc z Vend
          ContDiffOn ℝ 1 H J → MapsTo Prod.snd T J →
          IsDoubleNullSolution 3 Λ T L R P ∧ T ⊆ closure (interior T) ∧
          Vend < 0 ∧ z < Vend ∧ 2 ≤ m ∧
          (∀ q ∈ T,
            let X := |q.1|
            let V := |q.2|
            let Y := (V/K)^(1/β)
            let j := derivWithin H J q.2
            let Q := fun f => Real.exp (-H q.2)^2*
              (partialV T (partialV T f) q-j*partialV T f q)
            q.1 < 0 ∧ X ≤ 1 ∧ 0 < V ∧ V ≤ 1 ∧
            |H q.2| ≤ Real.log 2 ∧ |j| ≤ J₀*eps ∧
            X/4 ≤ R q ∧ R q ≤ X ∧
            lo*(X^(a+2)+V^(2*m-1)) ≤ partialV T R q ∧
            partialV T R q ≤ hi*(X^(a+2)+V^(2*m-1)) ∧
            lo*X^a ≤ L q ∧ L q ≤ hi*X^a ∧
            abs (partialU T P q-d/X) ≤ C*X^(1-alphaEps c eps) ∧
            |partialV T P q| ≤ C*(V^(m-1)*X^(-(1/2):ℝ)+X^(a+1)) ∧
            |Real.exp (2*H q.2)*Q R| ≤
              C₂*(X^(2*a+3)+X^(a+2)*V^(m-1)*Y^(-(1/2):ℝ)+V^(2*m-2)) ∧
            |Real.exp (2*H q.2)*Q (partialU T R)| ≤
              C₂*(X^(2*a+2)+X^(a+1)*V^(m-1)*Y^(-(1/2):ℝ)) ∧
            |Real.exp (2*H q.2)*(Real.sqrt (R q)*Q P)| ≤ C₂*(X^(2*a+5/2)+V^(m-2))) := by
  obtain ⟨η₀,hη₀,hEx⟩ := hB n hn Λ hΛ
  obtain ⟨UB,hUB,eB,heB,heBN,C₂,hC₂,Cγ,hCγ,Cd,hCd,Cr,hCr,Cu,hCu,
    lo,hlo,hi,hhi,C,hC,B,hB,J₀,hJ₀,hDev⟩ := hEx η₀ ⟨hη₀,le_rfl⟩
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  let b1Range := rr64B1_constructedSourceContract hn hΛ 0 le_rfl
  let ηS : ℝ := (6*(n:ℝ)-1)/(320*(n:ℝ)^2)
  have hηS : ηS ∈ Ioc (0:ℝ) ((6*(n:ℝ)-1)/(160*(n:ℝ)^2)) := by
    have hnPos : (0 : ℝ) < n := by linarith
    have hnum : 0 < 6*(n:ℝ)-1 := by linarith
    exact ⟨div_pos hnum (by positivity),
      div_le_div_of_nonneg_left hnum.le (by positivity)
        (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg (n:ℝ)))⟩
  let sidesRange := (FrontierSIDES.rr64b2Sides_source hn hΛ).choose_spec.2 ηS hηS
  let U2 := min b1Range.choose sidesRange.choose
  let e2 := min (min b1Range.choose_spec.2.choose sidesRange.choose_spec.2.choose) (1/3184:ℝ)
  let UCommon := min UB U2
  let e := min eB e2
  have hUCommon : 0 < UCommon :=
    lt_min hUB (lt_min b1Range.choose_spec.1 sidesRange.choose_spec.1)
  have he : 0 < e := lt_min heB
    (lt_min (lt_min b1Range.choose_spec.2.choose_spec.1 sidesRange.choose_spec.2.choose_spec.1)
      (by norm_num))
  have heN : e ≤ 1/(200*(n:ℝ)^2) := (min_le_left ..).trans heBN
  obtain ⟨UP,hUP,hPast⟩ := firstStrip_compactPastCover hΛ
  obtain ⟨UC,hUC,hBoundary⟩ := firstStrip_continuationBoundary hΛ
  let U := min (min UCommon UP) (min UC (min (1/2) (1/(4*Cr))))
  have hU : 0 < U := by dsimp [U]; positivity
  have hU₁ : U ≤ 1/2 :=
    (min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))
  let A := (2 : ℝ)^(2*(n : ℝ))
  have hA : 1 ≤ A := Real.one_le_rpow (by norm_num) (by positivity)
  let D := 4*A*C₂
  have hD : 0 < D := by dsimp [D]; exact mul_pos (mul_pos (by norm_num) (by linarith only [hA])) hC₂
  refine ⟨U,hU,hU₁,e,he,heN,lo,hlo,hi,hhi,C,hC,J₀,hJ₀,D,hD,?_⟩
  intro uIn hu V₀ hV₀ Ωb rb φb hBack hCenter eps heps
    c t d a b m β K I S vEnd Vend σ F T w Ω r φ s hs hΩ hr hφ hSol hStrip
    hCenterE hData H R P L z hz J hH hMap
  have hU₀ (u : ℝ) (h : U ≤ u) : uIn ∈ Ico (-u) 0 :=
    ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have hc := b0c_sq_eq n hn
  have hPar := rrP_sourceParameterBounds hn hc
  have hepsN : eps ≤ 1/(200*(n:ℝ)^2) := heps.2.le.trans ((min_le_left ..).trans heN)
  have heps16 : eps ≤ 1/16 := hepsN.trans
    (one_div_le_one_div_of_le (by norm_num) (by nlinarith only [hnR,sq_nonneg ((n:ℝ)-4)]))
  have hSh := rrP_parameterShifts hPar.1 hPar.2 heps.1.le heps16
  have haL : 3/4 ≤ a := hSh.2.2.2.1.le
  have ha₁ : a < 1 := hSh.2.2.2.2.1.trans_lt hPar.2
  have ha₀ : 0 < a := (by norm_num : (0:ℝ) < 3/4).trans_le haL
  have hd := sq_pos_iff.mp ha₀
  have ht := uEps_neg heps.1
  have hIn : uIn < t := ((bn01_between_iff hu.2 (by linarith only [hu.1,hU₁]) heps.1).mpr
    (heps.2.trans_le (min_le_right ..))).1
  have hv : vEnd < 0 := vCurveEps_neg c Λ eps _ hΛ hd ht
  have hVend : Vend < 0 := neg_neg_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr hv.ne) _)
  have hσ : σ < Vend := by
    apply neg_lt_neg
    exact Real.rpow_lt_rpow (abs_nonneg vEnd)
      (by rw [abs_of_neg hv,abs_of_neg ht]; exact neg_lt_neg s.hab)
      (one_div_pos.mpr (mul_pos (by norm_num) (one_div_pos.mpr (mul_pos (by norm_num)
        (sub_pos.mpr ha₁)))))
  have hms := rr64bW_indexBounds hn hc heps.1.le heps16
  have hm₀ : 0 < m := by linarith only [hms.1]
  have hmN : 2*m ≤ 2*(n:ℝ) := mul_le_mul_of_nonneg_left hms.2.1 (by norm_num)
  have hm : 2 ≤ m := by
    have h := (RrChainE.rr64b_realExponentMargins hn hc heps.1.le hepsN).1
    change 1/2 < m-2-m/(a+2) at h
    linarith only [h,div_nonneg hm₀.le (show 0 ≤ a+2 by positivity)]
  have hShape : T = {q : ℝ × ℝ | uIn ≤ q.1 ∧ q.1 ≤ t ∧
      -(K*|q.1|^β) ≤ q.2 ∧ q.2 ≤ -(K*|t|^β)} :=
    firstStripPower_eq_realFirstStrip hΛ hd ha₁ ht
  have hK : 0 < K := (firstStripPower_coefficient_uniform hΛ haL ha₁).1
  have hβ : 0 < β := (Riid288.curveC_exponents haL ha₁).2.1
  have hβ₁ : β ≤ 1 := by dsimp [β,alphaEps]; nlinarith only [haL]
  have hCl : T ⊆ closure (interior T) := by
    rw [hShape]
    exact (realFirstStrip_calculus hIn ht hK hβ hβ₁).2.2.2
  obtain ⟨hUnion,_,_⟩ := hPast c eps heps.1 haL uIn
    (hU₀ UP ((min_le_left ..).trans (min_le_right ..))) vEnd le_rfl
  have hAboveS : ∀ p ∈ S, p.1 < p.2 := (hBoundary c eps heps.1 haL uIn
    (hU₀ UC ((min_le_right ..).trans (min_le_left ..))) hIn).2
  have hCurve (x : ℝ) (hx : x ∈ Icc uIn t) : (x,vCurveEps c Λ eps x) ∈ S := by
    have hcur := (rr64bW_curveStrictMono hΛ hd).monotoneOn (hx.2.trans ht.le) ht.le hx.2
    exact ⟨⟨hx.1,hx.2,le_rfl,hcur.trans hv.le⟩,hcur⟩
  have hAbove (x : ℝ) (hx : x ∈ Icc uIn t) : x < vCurveEps c Λ eps x :=
    hAboveS _ (hCurve x hx)
  have hPowerTo (p : ℝ × ℝ) (hp : p ∈ S) : w (F p) = p := by
    exact Prod.ext rfl (negativePowerChart_inverse (p := b) (sub_pos.mpr ha₁).ne'
      (hp.2.trans_lt hv))
  have hw : MapsTo w T S := by
    rintro q ⟨p,hp,rfl⟩
    rwa [hPowerTo p hp]
  have hRead : IsDoubleNullSolution 3 Λ T L R P :=
    (firstStripPower_solution_iff hΛ heps.1 hd ha₁ 3).2 hStrip
  obtain ⟨_,_,η,XL,Ωm,rm,φm,_hmix,dev,_hMax,hIDiff,hID,hCen',hData',_hCov,hSD,
    hSol',hStrip',hPower',hPhysical,hRadRead,hSize,hPoint,
    s',z',hz',_hdom',hs',hΩ',hr',hφ',hH',hMap',_hThat',_hEnd',hHSize,
    _hFirst',hCorr, _⟩ :=
    hDev uIn (hU₀ UCommon ((min_le_left ..).trans (min_le_left ..)))
      V₀ hV₀ Ωb rb φb hBack hCenter eps heps
  have hSlope (x : ℝ) (hx : x ∈ Icc uIn t) : 0 < partialV S dev.radius (x,vCurveEps c Λ eps x) := by
    let p := (x,vCurveEps c Λ eps x)
    have hp : p ∈ S := hCurve x hx
    have hq : F p ∈ T := mem_image_of_mem F hp
    have hPos : 0 < partialV T (dev.radius ∘ w) (F p) :=
      (mul_pos hlo (add_pos_of_pos_of_nonneg
        (Real.rpow_pos_of_pos (abs_pos.mpr (hx.2.trans_lt ht).ne) _)
        (Real.rpow_nonneg (abs_nonneg _) _))).trans_le (hSize (F p) hq).2.1.1
    have hEq := (firstStripPower_partials hΛ heps.1 hd ha₁ hStrip' p hp
      (hStrip'.2.2.2.1.differentiableOn (by norm_num) _ hp)).2
    change partialV T (dev.radius ∘ w) (F p) = _ at hEq
    rw [hEq] at hPos
    have hFac : 0 ≤ 2*m*|p.2|^a := by positivity
    exact pos_of_mul_pos_right hPos hFac
  have hCone (v : ℝ) (hv : v ∈ Icc t vEnd) : (t,v) ∈ I := ⟨hIn.le,le_rfl,hv.1,hv.2⟩
  obtain ⟨hEO,hER,hEP,hTrace⟩ := rrF1FA_supplied_agreement hΛ heps.1 hd hIn.le
    s s' hUnion hAbove hs hs' hΩ hr hφ hΩ' hr' hφ' hCenterE hCen'
    hSol hSol' hStrip hStrip' hSlope
    (fun v hv => ((hData v (hCone v hv)).1).trans ((hData' v (hCone v hv)).1).symm)
    (fun v hv => ((hData v (hCone v hv)).2).trans ((hData' v (hCone v hv)).2).symm)
  let R' := dev.radius ∘ w
  let P' := dev.scalar ∘ w
  let L' := fun q => dev.lapse (w q)/(b*(-(w q).2)^(b-1))
  have hR : EqOn R R' T := fun q hq => hER (Or.inr (hw hq))
  have hP : EqOn P P' T := fun q hq => hEP (Or.inr (hw hq))
  have hL : EqOn L L' T := fun q hq => congrArg (fun X => X/(b*(-(w q).2)^(b-1)))
    (hEO (Or.inr (hw hq)))
  let H' := fun W => if σ < W then
      eps*(2-eps)*Real.log (2*partialV s'.domain s'.radius (t,outgoingPowerInverse m W))
    else eps*(2-eps)*Real.log (2*partialV s'.domain s'.radius (t,outgoingPowerInverse m σ))
  let J' := Icc z' Vend
  let χ' := renormalizedV H' Vend
  have hHmax : H' = fun W => let v := outgoingPowerInverse m (max σ W)
      eps*(2-eps)*Real.log (2*partialV s'.domain s'.radius (t,v)) := by
    funext W
    by_cases h : σ < W
    · simp [H',h,max_eq_right h.le]
    · simp [H',h,max_eq_left (le_of_not_gt h)]
  have hEqH : EqOn H H' (Iic Vend) := by
    rw [hHmax]
    exact (rrF1T2_matchingConeChartAgreement s s' hv hm₀ hTrace).1
  have hEqJ (q : ℝ × ℝ) (hq : q ∈ T) :
      H q.2 = H' q.2 ∧ derivWithin H J q.2 = derivWithin H' J' q.2 := by
    let E := Icc (max z z') Vend
    have hqE : q.2 ∈ E := ⟨max_le (hMap hq).1 (hMap' hq).1,(hMap hq).2⟩
    have hE : max z z' < Vend := (max_lt hz hz').trans hσ
    have hL : E ⊆ J := fun _ h => ⟨(le_max_left ..).trans h.1,h.2⟩
    have hR : E ⊆ J' := fun _ h => ⟨(le_max_right ..).trans h.1,h.2⟩
    have hqle : q.2 ∈ Iic Vend := (hMap hq).2
    refine ⟨hEqH hqle,?_⟩
    calc
      _ = derivWithin H E q.2 := (derivWithin_subset hL (uniqueDiffOn_Icc hE _ hqE)
        (hH.differentiableOn one_ne_zero _ (hMap hq))).symm
      _ = derivWithin H' E q.2 := derivWithin_congr (hEqH.mono fun _ h => h.2) (hEqH hqle)
      _ = _ := derivWithin_subset hR (uniqueDiffOn_Icc hE _ hqE)
        (hH'.differentiableOn one_ne_zero _ (hMap' hq))
  refine ⟨hRead,hCl,hVend,hz.trans hσ,hm,?_⟩
  intro q hq X V Y j Q
  obtain ⟨p,hp,rfl⟩ := hq
  have hq : F p ∈ T := mem_image_of_mem F hp
  have hpNeg : p.1 < 0 := hp.1.2.1.trans_lt ht
  have hpV : p.2 < 0 := hp.2.trans_lt hv
  have hX : 0 < X := abs_pos.mpr hpNeg.ne
  have hXU : X ≤ U := by
    change |p.1| ≤ U
    rw [abs_of_neg hpNeg]
    exact neg_le.mp (hu.1.trans hp.1.1)
  have hX₁ : X ≤ 1 := hXU.trans (hU₁.trans (by norm_num))
  have hV : 0 < V := abs_pos.mpr (neg_neg_of_pos (Real.rpow_pos_of_pos (neg_pos.mpr hpV) _)).ne
  have hV₁ : V ≤ 1 := by
    change |-(-p.2)^b| ≤ 1
    rw [abs_neg,abs_of_nonneg (Real.rpow_nonneg (neg_pos.mpr hpV).le _)]
    exact Real.rpow_le_one (neg_pos.mpr hpV).le
      ((neg_le_neg (hAboveS p hp).le).trans (by simpa only [X,F,abs_of_neg hpNeg] using hX₁)) (sub_pos.mpr ha₁).le
  have hRadBound : |R (F p)-X/2| ≤ Cr*X^(a+2) := by
    change |r (w (F p)) - X/2| ≤ _
    rw [hPowerTo p hp,hER (Or.inr hp)]
    exact (hPhysical p hp).2.2.2.2.1
  have hCrSmall : Cr*X ≤ 1/4 := by
    have h := (le_div_iff₀ (show 0 < 4*Cr by positivity)).mp (hXU.trans
      ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))))
    nlinarith only [h]
  have hRadSmall : Cr*X^(a+2) ≤ X/4 := by
    rw [show X/4 = (1/4)*X by ring]
    have hExp : X^(a+2) ≤ X^2 := by
      simpa only [Real.rpow_two] using
        Real.rpow_le_rpow_of_exponent_ge hX hX₁ (show (2:ℝ) ≤ a+2 by linarith only [ha₀])
    exact (mul_le_mul_of_nonneg_left hExp hCr.le).trans (by
      rw [pow_two,← mul_assoc]
      exact mul_le_mul_of_nonneg_right hCrSmall hX.le)
  have hRad₁ : X/4 ≤ R (F p) := by linarith only [(abs_le.mp hRadBound).1,hRadSmall]
  have hRad₂ : R (F p) ≤ X := by linarith only [(abs_le.mp hRadBound).2,hRadSmall,hX]
  obtain ⟨hEq₁,hEq₂⟩ := hEqJ (F p) hq
  obtain ⟨hH₁,hJ₁⟩ := hHSize _ (hMap' hq)
  have hj : |j| ≤ J₀*eps := by change |derivWithin H J (F p).2| ≤ _; rwa [hEq₂]
  have hh : |H (F p).2| ≤ Real.log 2 := by rwa [hEq₁]
  have hR1 := partialV_congr hR hq
  have hP1 := partialV_congr hP hq
  have hPu := partialU_congr hP hq
  have hL1 := hSize (F p) hq
  have hPest := hPoint (F p) hq
  refine ⟨hpNeg,hX₁,hV,hV₁,hh,hj,hRad₁,hRad₂,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [hR1]
    exact hL1.2.1.1
  · rw [hR1]
    exact hL1.2.1.2
  · rw [hL hq]
    exact hL1.2.2.1
  · rw [hL hq]
    exact hL1.2.2.2
  · rw [hPu]
    exact hPest.1
  · rw [hP1]
    exact hPest.2.1
  let Q' := fun f => Real.exp (-H' (F p).2)^2*
    (partialV T (partialV T f) (F p)-derivWithin H' J' (F p).2*partialV T f (F p))
  have hQeq {f g : ℝ × ℝ → ℝ} (heq : EqOn f g T) : Q f = Q' g := by
    have h₁ : EqOn (partialV T f) (partialV T g) T := fun _ hq => partialV_congr heq hq
    dsimp only [Q,Q',j]
    rw [hEq₁,hEq₂, h₁ hq, partialV_congr h₁ hq]
  have hR₂ := hQeq hR
  have hR₃ := hQeq (fun _ hq => partialU_congr hR hq)
  have hP₂ := hQeq hP
  have hEqX : |-(V/K)^(1/β)| = Y := by
    rw [abs_neg,abs_of_nonneg (Real.rpow_nonneg (div_nonneg (abs_nonneg _) hK.le) _)]
  have hWeights (p₀ : ℝ) (hp₀ : 0 ≤ p₀) (hp₀n : p₀ ≤ 2*(n:ℝ)) :
      |χ' (F p).2|^p₀ ≤ A*V^p₀ :=
    rrF1FA_chart_weight hVend.le (hMap' hq) hH'.continuousOn
      (fun _ h => (hHSize _ h).1) hp₀ hp₀n
  have hExp : 0 ≤ Real.exp (2*H (F p).2) ∧ Real.exp (2*H (F p).2) ≤ 4 := by
    rw [two_mul,Real.exp_add]
    exact ⟨by positivity,(mul_le_mul (rrF1ChDef_jacobianBounds hh).2
      (rrF1ChDef_jacobianBounds hh).2 (Real.exp_nonneg _) (by norm_num)).trans (by norm_num)⟩
  have hRes := (hCorr (F p) hq).1
  have hRbound : |Q' R'| ≤ C₂*(X^(2*a+3)+X^(a+2)*|χ' (F p).2|^(m-1)*
      Y^(-(1/2):ℝ)+|χ' (F p).2|^(2*m-2)) := by
    have hRaw : |Q' R'| ≤ C₂*(X^(2*a+3)+X^(a+2)*|χ' (F p).2|^(m-1)*
        (abs (-(V/K)^(1/β)))^(-(1/2):ℝ)+|χ' (F p).2|^(2*m-2)) := hRes.1
    rwa [hEqX] at hRaw
  have hMbound : |Q' (partialU T R')| ≤ C₂*(X^(2*a+2)+X^(a+1)*|χ' (F p).2|^(m-1)*
      Y^(-(1/2):ℝ)) := by
    have hRaw : |Q' (partialU T R')| ≤ C₂*(X^(2*a+2)+X^(a+1)*|χ' (F p).2|^(m-1)*
        (abs (-(V/K)^(1/β)))^(-(1/2):ℝ)) := hRes.2.2.2.2.2.1
    rwa [hEqX] at hRaw
  have hPbound : |Real.sqrt (R (F p))*Q' P'| ≤ C₂*(X^(2*a+5/2)+|χ' (F p).2|^(m-2)) := by
    rw [hR hq]
    rw [add_comm (X^(2*a+5/2))]
    exact hRes.2.1
  have hInc (γ : ℝ) : X^γ ≤ A*X^γ := le_mul_of_one_le_left (by positivity) hA
  have hMul (γ : ℝ) : X^γ*|χ' (F p).2|^(m-1)*Y^(-(1/2):ℝ) ≤
      A*(X^γ*V^(m-1)*Y^(-(1/2):ℝ)) := by
    have hY : 0 ≤ Y := by dsimp [Y]; positivity
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hWeights (m-1) (by linarith only [hm])
        (by linarith only [hmN,hm])) (by positivity : 0 ≤ X^γ))
      (Real.rpow_nonneg hY (-(1/2):ℝ))
    exact h.trans_eq (by ring)
  have transfer {f target bound : ℝ}
      (hf : |f| ≤ C₂*bound) (hbound : bound ≤ A*target) :
      |Real.exp (2*H (F p).2)*f| ≤ D*target := by
    rw [abs_mul,abs_of_nonneg hExp.1]
    calc
      _ ≤ 4*(C₂*bound) := mul_le_mul hExp.2 hf (abs_nonneg _) (by norm_num)
      _ ≤ 4*(C₂*(A*target)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hbound hC₂.le) (by norm_num)
      _ = _ := by dsimp [D]; ring
  refine ⟨?_,?_,?_⟩
  · rw [hR₂]
    apply transfer hRbound
    have hVwt := hWeights (2*m-2) (by linarith only [hm]) (by linarith only [hmN])
    linarith only [hInc (2*a+3),hMul (a+2),hVwt]
  · rw [hR₃]
    apply transfer hMbound
    linarith only [hInc (2*a+2),hMul (a+1)]
  · rw [hP₂]
    apply transfer hPbound
    have hVwt := hWeights (m-2) (by linarith only [hm]) (by linarith only [hmN,hm])
    linarith only [hInc (2*a+5/2),hVwt]

end CriticalCollapse.Cond
