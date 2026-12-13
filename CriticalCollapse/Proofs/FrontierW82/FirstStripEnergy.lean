module

public import CriticalCollapse.Proofs.FrontierRR.RegionIDifferences
public import CriticalCollapse.Proofs.RrChainA.ParameterSource
public import CriticalCollapse.Proofs.RrChainB.FirstStripConstructedContract
public import CriticalCollapse.Proofs.FrontierGT.BackgroundCurve
public import CriticalCollapse.Proofs.RrChainE.FirstStripPhysicalBootstrapEnergy
public import CriticalCollapse.Proofs.Prio12.BackgroundConeIdentification
public import CriticalCollapse.Proofs.RrChainA.PrescribedRegionIUniqueness
public import CriticalCollapse.Proofs.MiscBGB.FirstStripMixedDomain

@[expose] public section
namespace CriticalCollapse.FrontierW82

open Set B0 B0x287 DoubleNull Elem EpsChainB GammaCe Gcc258 Geom Gt36 LocRi191 MeasureTheory MiscBGB
  NCData RiiEps RiEps RrChainA RrChainB RrChainC RrChainE Rrx294

/-- Graph node RR-64-C1 (P63-65-RERUNS L.346–361, RR-63D-64C1 §§2.1–2.9).
On the prescribed development the two scalar energies improve by a
factor of two on the relative bootstrap past. The energy coefficients
and the epsilon cutoff precede the two logarithmic bootstrap constants.
The outgoing energy has the stronger exponent of (RR-A1). -/
theorem rr64C1 {n : ℕ} {Λ eta : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0)
    (heta : eta ∈ Ioc (0 : ℝ) 1) :
    ∃ B₁ > (0 : ℝ), ∃ B₂ > (0 : ℝ), ∃ e > (0 : ℝ),
    ∀ M₃ M₄ : ℝ, 0 ≤ M₃ → 0 ≤ M₄ → ∃ U ∈ Ioc (0 : ℝ) 1,
      ∀ uIn ∈ Ico (-U) 0, ∀ V0 > 0,
      ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog (b0c n))
        (paperLapse n Ωb) (fun p => rb (toUV n p)) (fun p => φb (toUV n p)) →
      ∀ eps ∈ Ioo (0 : ℝ) (min e (eps1 uIn)),
      let c := b0c n
      let t := uEps eps
      let X := vCurveEps c Λ eps t
      let a := c^2
      let ae := (cEps c eps)^2
      let theta := eta/(40*(n : ℝ))
      let D := firstStripSourceDomain n Λ uIn eps
      let F := fun p : ℝ × ℝ => (p.1,b0vOfV n p.2)
      let a₀ := phiCenterLog (cEps c eps)
      ∃ (η : ℝ) (XL : ℝ → ℝ × ℝ × ℝ) (Ωm rm φm : ℝ × ℝ → ℝ),
        MixedData 3 Λ uIn t X η a₀ XL Ωm rm φm ∧
      ∃ dev : BackwardDevelopment 3 Λ (kM uIn t X) (dataM uIn t X)
        centerLine a₀ (fun p => Real.exp (mixedDatum t a₀ XL p).2.1)
        (fun p => (mixedDatum t a₀ XL p).1) (fun p => (mixedDatum t a₀ XL p).2.2),
        IsMaximalBackwardDevelopment dev ∧
        kM uIn t X ⊆ dev.domain ∧
        (∀ v ∈ Icc t X, dev.radius (t,v) = rb (toUV n (t,v)) ∧
          dev.scalar (t,v) = (1-eps)*φb (toUV n (t,v))) ∧
        (∀ p ∈ D, bgCommonLapse hn hΛ uIn p = Ωb p ∧
          bgCommonRadius hn hΛ uIn p = rb p ∧ bgCommonScalar hn hΛ uIn p = φb p) ∧
        |t|^(2*eta) ≤ eps^2 ∧
      let O := bgCommonLapse hn hΛ uIn
      let r := bgSourceRadius hn hΛ uIn ∘ F
      let phi := bgSourceScalar hn hΛ uIn ∘ F
      let OE := fun q => dev.lapse (F q)*derivWithin (b0vOfV n) (Iio 0) q.2
      let rE := dev.radius ∘ F
      let phiE := dev.scalar ∘ F
      let mu := fun y : ℝ => ((1-a)/(1-ae))*|y|^(2*(n : ℝ)*(ae-a))
      ∀ S : Set (ℝ × ℝ), IsBPast D S →
      (∀ q ∈ S,
        let w := |q.1|
        let rv := partialV D r q
        let rvE := partialV D rE q
        |Real.log (OE q/rvE)-Real.log (O q/rv)| ≤ M₃*eps*(1+Real.log (1/w)) ∧
        |Real.log (mu q.2*rvE)-Real.log rv| ≤ M₄*eps*(1+Real.log (1/w))) →
      let Vc := fun x => -|vCurveEps c Λ eps x|^(1/(2*(n : ℝ)))
      let uc := fun p : ℝ × ℝ => Function.invFunOn Vc (Icc uIn t) p.2
      let W := fun p : ℝ × ℝ =>
        (Icc p.1 (uc p) ×ˢ Icc (Vc p.1) (Vc (uc p))) ∩ {q | Vc q.1 ≤ q.2}
      let P := fun q => mu q.2*partialV D phiE q-(1-eps)*partialV D phi q
      let Q := fun q => partialU D phiE q-(1-eps)*partialU D phi q
      let E₁ := fun p : ℝ × ℝ =>
        (∫ y in Vc p.1..Vc (uc p), (P (p.1,y))^2)+(∫ q in W p, (P q)^2/|q.1|)
      let E₂ := fun p : ℝ × ℝ => ∫ x in p.1..uc p, |x|^a*(Q (x,p.2))^2
      let d₁ := a^2+2*a-1-4*theta
      let d₂ := (5*(n : ℝ)-1)/(4*(n : ℝ)^2)-4*theta
      (∀ p ∈ S, E₁ p ≤ (8*B₁)*eps^2*|p.1|^d₁ ∧ E₂ p ≤ (4*B₂)*eps^2*|p.1|^d₂) →
      ∀ p ∈ S,
        E₁ p ≤ ((8*B₁)/2)*eps^2*|p.1|^d₁ ∧
        E₂ p ≤ ((4*B₂)/2)*eps^2*|p.1|^d₂ ∧
        E₁ p ≤ ((8*B₁)/2)*eps^2*|p.1|^(2-(8*(n : ℝ)-1)/(4*(n : ℝ)^2)-2*eta) ∧
        E₂ p ≤ ((4*B₂)/2)*eps^2*|p.1|^((5*(n : ℝ)-1)/(4*(n : ℝ)^2)-2*eta) := by
  obtain ⟨UD,hUD,eD,heD,C,hC,HD⟩ := FrontierRR.rr63D_constructedSourceContract hn hΛ heta
  obtain ⟨UB,hUB,eB,heB,heB16,Cγ,hCγ,Cd,hCd,Cr,hCr,Cu,hCu,lo,hlo,hi,hhi,
    C₀,hC₀,B₀,hB₀,J₀,hJ₀,HB⟩ := rr64B1_constructedSourceContract hn hΛ 0 le_rfl
  obtain ⟨UG,hUG,_,EG,hEG,_,HG⟩ := bgStrip_curve_inclusion hn (b0Par_c_sq n hn) hΛ
  obtain ⟨UP,hUP,hUP1,_,_,_,_,_,_,eBase,heBase,HP⟩ := rrP_source hn hΛ heta.1
  obtain ⟨eA,heA,HA⟩ := rr64c1_absorbEpsilonEndpoint heta.1
  obtain ⟨B₁,hB₁,B₂,hB₂,HE⟩ :=
    rr64c1_physicalEnergyOnBootstrapPast hn hΛ heta.1 heta.2 hC.le hC.le
  let e := min eD (min eB (min EG (min eA (min eBase 1))))
  have he₀ : 0 < e := lt_min heD (lt_min heB (lt_min hEG (lt_min heA (lt_min heBase one_pos))))
  have heCuts : e ≤ eD ∧ e ≤ eB ∧ e ≤ EG ∧ e ≤ eA ∧ e ≤ min eBase 1 := by
    simp [e,min_le_iff]
  obtain ⟨heD',heB',heG',heA',heP'⟩ := heCuts
  refine ⟨B₁,hB₁,B₂,hB₂,e,he₀,?_⟩
  intro M₃ M₄ hM₃ hM₄
  obtain ⟨UE,hUE,eE,heE,run⟩ := HE hM₃ hM₄
  let U := min (min (UE/2) |uEps eE|) (min UD (min UB (min UG (min UP (bgSourceCutoff hn hΛ)))))
  have hUCuts : U ≤ UE/2 ∧ U ≤ UD ∧ U ≤ UB ∧ U ≤ UG ∧ U ≤ UP ∧
      U ≤ bgSourceCutoff hn hΛ ∧ U ≤ |uEps eE| := by simp [U,min_le_iff]
  obtain ⟨hUE',hUD',hUB',hUG',hUP',hUS',hUEps⟩ := hUCuts
  refine ⟨U,⟨lt_min (lt_min (half_pos hUE.1) (abs_pos.mpr (uEps_neg heE).ne))
    (lt_min hUD (lt_min hUB (lt_min hUG (lt_min hUP (bgSourceCutoff_pos hn hΛ))))),
    hUE'.trans ((half_lt_self hUE.1).le.trans hUE.2)⟩,?_⟩
  intro uIn hu V0 hV0 Ωb rb φb hBg hCenter eps he c t X a ae theta D F a₀
  have liftU {Z : ℝ} (hZ : U ≤ Z) : uIn ∈ Ico (-Z) 0 :=
    ⟨(neg_le_neg hZ).trans hu.1,hu.2⟩
  have liftE {Z : ℝ} (hZ : e ≤ Z) : eps ∈ Ioo 0 (min Z (eps1 uIn)) :=
    ⟨he.1, he.2.trans_le (min_le_min_right _ hZ)⟩
  have heSmall := he.2.le.trans (min_le_left _ _)
  have heIn := he.2.trans_le (min_le_right _ _)
  have h16 := heSmall.trans (heB'.trans heB16)
  have hAbsU : |uIn| ≤ U := by rw [abs_of_neg hu.2]; exact neg_le.mp hu.1
  have hU1 : U < 1 := hUE'.trans_lt ((half_lt_self hUE.1).trans_le hUE.2)
  have htIn : uIn < t :=
    ((bn01_between_iff hu.2 ((neg_lt_neg hU1).trans_le hu.1) he.1).mpr heIn).1
  -- The admissibility bound lets the analytic cutoff enter through U.
  have heEnergy : eps ≤ eE := by
    by_contra! h
    have hAnti := bn01_strictAntiOn (show eE ∈ Ioi (0 : ℝ) from heE)
      (show eps ∈ Ioi (0 : ℝ) from he.1) h
    rw [abs_of_neg (uEps_neg heE)] at hUEps
    have hEnd : uEps eE ≤ -U := by simpa only [neg_neg] using neg_le_neg hUEps
    exact (htIn.trans hAnti).not_ge (hEnd.trans hu.1)
  have htNeg := uEps_neg he.1
  have hc := b0c_sq_eq n hn
  obtain ⟨ha₀,ha₁⟩ := rrP_sourceParameterBounds hn hc
  have hcE : cEps c eps ≠ 0 :=
    mul_ne_zero (by linarith only [h16]) (b0Par_c_pos n hn).ne'
  have haE : ae < 1 :=
    (rrP_parameterShifts ha₀ ha₁ he.1.le h16).2.2.2.2.1.trans_lt ha₁
  have hXneg : X < 0 := vCurveEps_neg c Λ eps t hΛ hcE htNeg
  let I := regionIEps uIn t c Λ eps
  let T := {p : ℝ × ℝ | p.1 ∈ Icc uIn t ∧ vCurveEps c Λ eps p.1 ≤ p.2 ∧ p.2 ≤ X}
  have hOrder (x : ℝ) (hx : x ∈ Icc uIn t) : x ≤ vCurveEps c Λ eps x :=
    (HG eps uIn x he.1 (heSmall.trans heG') (hAbsU.trans hUG') hx).2.2.1
  have hUnion : I ∪ T = kM uIn t X :=
    firstStrip_rawDomain_eq_mixed htNeg.le hOrder
  have hStrip : T = firstStrip c Λ uIn eps := by
    ext p
    constructor
    · intro hp
      exact ⟨⟨hp.1.1,hp.1.2,hp.2.1,hp.2.2.trans hXneg.le⟩,hp.2.2⟩
    · intro hp
      exact ⟨⟨hp.1.1,hp.1.2.1⟩,hp.1.2.2.1,hp.2⟩
  obtain ⟨η,XL,Ωm,rm,φm,hMix,dev,hMax,hI,hID,hCI,hData,hCover,hSD,hSolT,
    _,_,_,hMetric,_,_⟩ := HB uIn (liftU hUB') V0 hV0 Ωb rb φb hBg hCenter eps (liftE heB')
  have htX : t < X := by
    have h := hMix.eta_right
    change t+η ≤ X at h
    linarith only [h,hMix.eta_pos]
  have hCone (v : ℝ) (hv : v ∈ Icc t X) : (t,v) ∈ I :=
    ⟨htIn.le,le_rfl,hv.1,hv.2⟩
  have hPhys : IsDoubleNullSolution 3 Λ (I ∪ T) dev.lapse dev.radius dev.scalar := by
    rw [hUnion]
    exact Model2.isDoubleNullSolution_mono dev.solution hCover (gtContU_uniqueDiff_kM htIn htX)
  have hSign (p : ℝ × ℝ) (hp : p ∈ T) : 0 < partialV (I ∪ T) dev.radius p := by
    have hpS := hStrip ▸ hp
    have hv := firstStrip_negativeOutgoing hΛ he.1 hcE p hpS
    let G := fun q : ℝ × ℝ => (q.1,negativePowerChart (1-ae) q.2)
    have hLower := (hMetric (G p) (mem_image_of_mem G hpS)).2.1.1
    have hChart := (negativePowerChart_partials (sub_pos.mpr haE)
      (fun q hq => firstStrip_negativeOutgoing hΛ he.1 hcE q hq) hSolT.2.1 hpS
      (hSolT.2.2.2.1.differentiableOn (by norm_num) p hpS)).2
    have hLower' := hLower.trans_eq hChart
    have hPos : 0 < partialV (firstStrip c Λ uIn eps) dev.radius p :=
      pos_of_mul_pos_right ((mul_pos hlo (add_pos_of_pos_of_nonneg
        (Real.rpow_pos_of_pos (abs_pos.mpr (hp.1.2.trans_lt htNeg).ne) _)
        (Real.rpow_nonneg (abs_nonneg _) _))).trans_le hLower')
        (inv_nonneg.mpr (mul_nonneg (sub_pos.mpr haE).le
          (Real.rpow_nonneg (neg_nonneg.mpr hv.le) _)))
    have hSub : firstStrip c Λ uIn eps ⊆ I ∪ T := hStrip ▸ subset_union_right
    rwa [Model2.partialV_subset hSub hSolT.2.1 hpS
      (hPhys.2.2.2.1.differentiableOn (by norm_num) p (Or.inr hp))] at hPos
  have hSolI := Model2.isDoubleNullSolution_mono dev.solution hID hI
  have huSrc := liftU hUS'
  have hBgEq := Prio12.rr64A_standingBackgroundNegative hn hΛ huSrc hV0 hBg hCenter
  obtain ⟨Z,hZ,hZE,_,hZR,hZP,_,hCZ,_,_,_,hRows⟩ :=
    HD c hc uIn (liftU hUD') eps (liftE heD')
  change Z.domainEps = I at hZE
  have hφZ : EqOn Z.phi (bgSourceScalar hn hΛ uIn) Z.domain := by
    intro p hp
    simpa only [show c = b0c n from rfl,div_self (b0Par_c_pos n hn).ne',one_mul] using hZP hp
  have hRcone (v : ℝ) (hv : v ∈ Icc t X) :
      dev.radius (t,v) = Z.radiusEps (t,v) := by
    have hp : (t,v) ∈ b0D uIn := ⟨htIn.le,hv.1,hv.2.trans_lt hXneg⟩
    rw [(hData v (hCone v hv)).1,Z.radius_data v hv,hZR (Z.cone v hv)]
    exact (hBgEq _ hp).2.1
  have hPcone (v : ℝ) (hv : v ∈ Icc t X) :
      dev.scalar (t,v) = Z.phiEps (t,v) := by
    have hp : (t,v) ∈ b0D uIn := ⟨htIn.le,hv.1,hv.2.trans_lt hXneg⟩
    rw [(hData v (hCone v hv)).2,Z.scalar_data v hv,hφZ (Z.cone v hv)]
    exact congrArg ((1-eps)*·) (hBgEq _ hp).2.2
  have hZpos (v : ℝ) (hv : v ∈ Icc t X) : 0 < partialV I Z.radiusEps (t,v) := by
    rw [← hZE,Z.dRadius_eq hv]
    exact Z.dRadius_pos v hv
  have hZSol : IsDoubleNullSolution 3 Λ I Z.OmegaEpsSq Z.radiusEps Z.phiEps :=
    hZE ▸ Z.solutionEps
  have hZCentre : HasCenterData I a₀ Z.OmegaEpsSq Z.radiusEps Z.phiEps := hZE ▸ hCZ
  have hEq := r63b4_prescribedRegionI_eq hΛ htNeg htIn.le htX hSolI hZSol hCI hZCentre
    hRcone hPcone hZpos
  have hRE : EqOn dev.radius Z.radiusEps I := fun p hp => (hEq p hp).2.1
  have hPE : EqOn dev.scalar Z.phiEps I := fun p hp => (hEq p hp).2.2
  obtain ⟨_,_,_,_,_,_,_,hParameters,_⟩ := HP 1 one_pos
  obtain ⟨_,_,_,_,_,_,_,_,hRegion⟩ := hParameters c eps hc he.1 (heSmall.trans heP')
  have hSub : I ⊆ Z.domain := by
    rw [hZ]
    exact (hRegion uIn (liftU hUP')).2.1
  have hR (p : ℝ × ℝ) (hp : p ∈ I) :
      |radiusDifference (bgSourceRadius hn hΛ uIn) dev.radius p| ≤
        C*eps*(bgSourceRadius hn hΛ uIn p)^2*|p.1| ∧
      |partialU I (radiusDifference (bgSourceRadius hn hΛ uIn) dev.radius) p| ≤
        C*eps*bgSourceRadius hn hΛ uIn p*|p.1| := by
    have hd : EqOn (radiusDifference (bgSourceRadius hn hΛ uIn) dev.radius)
        (radiusDifference Z.radius Z.radiusEps) I :=
      fun q hq => by rw [radiusDifference,hRE hq,← hZR (hSub hq),radiusDifference]
    obtain ⟨_,_,_,hDu,hD,_⟩ := hRows p (hZE.symm ▸ hp)
    rw [hZE,hZR (hSub hp)] at hDu
    rw [hZR (hSub hp)] at hD
    rw [hd hp,DoubleNull.partialU_congr hd hp]
    exact ⟨hD,hDu⟩
  have hΦ (x : ℝ) (hx : x ∈ Icc uIn t) :
      let q := (x,vCurveEps c Λ eps x)
      let f := scalarDifference (bgSourceScalar hn hΛ uIn) dev.scalar eps
      let δ := 1+(a+1)/2-a*(a+1)
      |partialU I f q| ≤ C*eps*|x|^(δ-4*theta) ∧
      |partialV I f q| ≤ C*eps*(|x|^(a+1)*|q.2|^(-a)*|x/q.2|^theta+|x|^(δ-4*theta)) := by
    intro q f δ
    have hq : q ∈ I := ⟨hx.1,hx.2,hOrder x hx,le_rfl⟩
    have hd : EqOn f (scalarDifference Z.phi Z.phiEps eps) I :=
      fun p hp => by simp only [f,scalarDifference,hPE hp,hφZ (hSub hp)]
    obtain ⟨_,_,_,_,_,_,hDu,hDv,_⟩ := hRows q (hZE.symm ▸ hq)
    have hδ : 1+a*(a+1)/(2*a)-a*(a+1) = δ := by
      dsimp only [δ]
      have ha : 0 < a := (by norm_num : (0 : ℝ) < 7/8).trans_le ha₀
      field_simp [ha.ne']
    rw [hZE,hδ] at hDu hDv
    rw [DoubleNull.partialU_congr hd hq,DoubleNull.partialV_congr hd hq]
    exact ⟨hDu,hDv⟩
  refine ⟨η,XL,Ωm,rm,φm,hMix,dev,hMax,hCover,
    fun v hv => hData v (hCone v hv),?_,(HA eps he.1 (heSmall.trans heA')).1,?_⟩
  · intro p hp
    have hpImage := hp
    change p ∈ firstStripSourceDomain n Λ uIn eps at hpImage
    rw [first_strip_source_eq_image (by omega : 1 ≤ n) hΛ] at hpImage
    obtain ⟨q,hq,rfl⟩ := hpImage
    have hqT : q ∈ T := ⟨⟨hq.1.1,hq.1.2.1⟩,hq.1.2.2.1,hq.2⟩
    have hqK : q ∈ kM uIn t X := hUnion ▸ Or.inr hqT
    have hqNeg : q.2 < 0 := hqT.2.2.trans_lt hXneg
    have hqBg : q ∈ b0D uIn := ⟨hqK.1,hqK.2.2.1,hqNeg⟩
    obtain ⟨hO,hR,hP⟩ := hBgEq q hqBg
    have hInv := (background_power_chart 2 hn).leftInvOn hqNeg
    refine ⟨?_,?_,?_⟩
    · rw [bgCommon_lapse_eq hn hΛ uIn _ (b0Vchart_neg hqNeg)]
      change (2*(n:ℝ)*|b0Vchart n q.2|^(2*(n:ℝ)-1)) *
        bgSourceLapse hn hΛ uIn (q.1,b0vOfV n (b0Vchart n q.2)) = Ωb (toUV n q)
      rw [hInv,← hO]
      have hj := abs_pos.mpr (b0Vchart_neg (n := n) hqNeg).ne
      have hJ : (2*(n:ℝ)*|b0Vchart n q.2|^(2*(n:ℝ)-1)) ≠ 0 := by positivity
      exact mul_div_cancel₀ _ hJ
    · simpa only [bgCommonRadius,B0.toUV,hInv] using hR.symm
    · simpa only [bgCommonScalar,B0.toUV,hInv] using hP.symm
  · intro O r phi OE rE phiE mu S hS hLogs Vc uc W P Q E₁ E₂ d₁ d₂ hBoot p hp
    obtain ⟨_,h₁,h₂,h₃,h₄,_⟩ :=
      run he.1 heEnergy heIn htIn
        (hAbsU.trans (hUE'.trans (half_lt_self hUE.1).le)) hPhys hSign hR hΦ
        S hS hLogs hBoot p hp
    exact ⟨h₁,h₂,h₃,h₄⟩

end CriticalCollapse.FrontierW82
