module

public import CriticalCollapse.Proofs.EpsChainB.FirstStripBondiConeTransfer
public import CriticalCollapse.Proofs.EpsChainB.FirstStripBondiCurveWeight
public import CriticalCollapse.Proofs.EpsChainB.FirstStripCompleteMatchingData
public import CriticalCollapse.Proofs.EpsChainB.FirstStripCanonicalBondiCone
public import CriticalCollapse.Proofs.EpsChainB.FirstStripConeAnomalyAgreement
public import CriticalCollapse.Proofs.EpsChainB.FirstStripFixedConeLabels
public import CriticalCollapse.Proofs.EpsChainB.FirstStripPrescribedSideRows
public import CriticalCollapse.Proofs.EpsChainB.FirstStripScalarValue

@[expose] public section

namespace CriticalCollapse.EpsChainB

open Set B0 B0x287 BdBondi Elem FrontierSIDES FrontierW74 GammaCe Gcc258 Geom LocRi191
  NCData Prio12 Ri211 RrChainA RrChainB RrChainC Rrx294

/-- RIIE1-E (E4) and BN-05(d). The canonical radius datum on the
actual incoming cone of the prescribed first-strip development is
uniformly bounded in C3. The coefficient is fixed for the incoming
time before the background, exterior cutoff and perturbation. -/
theorem firstStrip_standingBondiScalar {n : ℕ} {Λ eta : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 ≤ A)
    (hEta : eta ∈ Ioc (0:ℝ) ((6*(n:ℝ)-1)/(160*(n:ℝ)^2))) :
    ∃ U > 0, ∀ uIn ∈ Ico (-U) (0:ℝ), ∃ B > 0, ∃ e > 0,
      ∀ V₀ > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog (b0c n))
        (paperLapse n Ωb) (fun p => rb (toUV n p)) (fun p => φb (toUV n p)) →
      ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
      let c := b0c n
      let t := uEps eps
      let X := epsilonSeam c Λ eps
      let S := firstStrip c Λ uIn eps
      let RI := regionIEps uIn t c Λ eps
      let a₀ := phiCenterLog (cEps c eps)
      ∃ (δ : ℝ) (XL : ℝ → ℝ × ℝ × ℝ) (Ωm rm φm : ℝ × ℝ → ℝ),
        MixedData 3 Λ uIn t X δ a₀ XL Ωm rm φm ∧
        ∃ d : BackwardDevelopment 3 Λ (kM uIn t X) (dataM uIn t X)
          centerLine a₀ (fun p => Real.exp (mixedDatum t a₀ XL p).2.1)
          (fun p => (mixedDatum t a₀ XL p).1) (fun p => (mixedDatum t a₀ XL p).2.2),
          IsMaximalBackwardDevelopment d ∧
          kM uIn t X ⊆ d.domain ∧
          (∀ v, (t,v) ∈ RI → d.radius (t,v) = rb (toUV n (t,v)) ∧
            d.scalar (t,v) = (1-eps)*φb (toUV n (t,v))) ∧
          IsDoubleNullSolution 3 Λ S d.lapse d.radius d.scalar ∧
          let I := Icc (vCurveEps c Λ eps uIn) X
          let R := fun v => d.radius (uIn,v)
          let J := R '' I
          let f := (fun v => d.scalar (uIn,v)) ∘ Function.invFunOn R I
          StrictMonoOn R I ∧ ContDiffOn ℝ 3 f J ∧
          (∀ j : ℕ, j ≤ 3 → ∀ ρ ∈ J, |iteratedDerivWithin j f J ρ| ≤ B) ∧
          ∀ v ∈ I, ∀ j : ℕ, j ≤ 3 → |((radial S d.radius)^[j] d.scalar) (uIn,v)| ≤ B := by
  obtain ⟨UB,hUB,eB,heB,_,_,_,_,_,Cr,hCr,Cu,hCu,lo,hlo,_,_,C,hC,B₁,hB₁,_,_,HB⟩ :=
    rr64B1_constructedSourceContract hn hΛ A hA
  obtain ⟨M,hM,HS⟩ := firstStrip_prescribedSideRows hn hΛ
  obtain ⟨US,hUS,eS,heS,HS'⟩ := HS eta hEta
  obtain ⟨UW,hUW,_,_,HW⟩ := rr64b2Sides_sourceLabelWeights hn hΛ
  obtain ⟨UL,hUL,HL⟩ := firstStrip_fixedConeLabels hn hΛ
  obtain ⟨K,hK,HK⟩ := firstStrip_bondiCurveWeight hn hΛ
  obtain ⟨UR,hUR,_,HR⟩ := rr64B1_pointwiseRadiusComparisons hCr.le hCu.le
  obtain ⟨Ca,hCa,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,HA⟩ :=
    firstStrip_completeMatchingData hn hΛ
  have hEta' : eta ∈ Ioc (0:ℝ) 1 := by
    refine ⟨hEta.1,hEta.2.trans ?_⟩
    have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
    apply (div_le_iff₀ (by positivity)).2
    nlinarith only [hn',sq_nonneg ((n:ℝ)-4)]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,UA,hUA,eA,heA,HA'⟩ := HA eta hEta'
  let uA := ((2:ℝ)^(33/20:ℝ)*curveCoeffEps
    (Real.sqrt ((2*(n:ℝ)-1)/(2*(n:ℝ)))) Λ 0)^(-4/7:ℝ)
  have huA : 0 < uA := (rr64A_sourceCurveCutoff hn hΛ).1
  let U := min (min UB US) (min (min (min UW UL) (min UR (min UA uA))) 1)
  refine ⟨U,lt_min (lt_min hUB hUS) (lt_min
    (lt_min (lt_min hUW hUL) (lt_min hUR (lt_min hUA huA))) one_pos),?_⟩
  intro uIn hu
  have hCut {U' : ℝ} (h : U ≤ U') : uIn ∈ Ico (-U') 0 :=
    ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have hu₁ := hCut (min_le_of_right_le (min_le_right _ _) : U ≤ 1)
  have hU₀ : 0 < |uIn| := abs_pos.mpr hu.2.ne
  have hU₁ : |uIn| ≤ 1 := by rw [abs_of_neg hu.2]; linarith only [hu₁.1]
  have hUR' : |uIn| ≤ UR := by
    have hh := hCut (min_le_of_right_le (min_le_of_left_le
      (min_le_of_right_le (min_le_left _ _))) : U ≤ UR)
    rw [abs_of_neg hu.2]
    exact neg_le.mp hh.1
  obtain ⟨eL,heL,HL'⟩ := HL uIn (hCut (min_le_of_right_le
    (min_le_of_left_le (min_le_of_left_le (min_le_right _ _)))))
  obtain ⟨_,_,HA''⟩ := HA' uIn (hCut (min_le_of_right_le
    (min_le_of_left_le (min_le_of_right_le (min_le_right _ _)))))
  let lo' := lo/(2*(2:ℝ)^(2*(n:ℝ)))
  let C₁ := 2*B₁*(2:ℝ)^(n:ℝ)
  let κ := min (1/4:ℝ) lo'
  let C₂ := max C₁ M
  have hLo : 0 < lo' := by dsimp [lo']; positivity
  have hκ : 0 < κ := lt_min (by norm_num) hLo
  have hC₁ : 0 < C₁ := by dsimp [C₁]; positivity
  have hC₂ : 0 < C₂ := hM.trans_le (le_max_right _ _)
  obtain ⟨N,hN,HN⟩ := firstStrip_bondiScalarBoundsFromSideRows hU₀ hU₁ hκ hC₂ hK
  let c := b0c n
  let β := 2-alphaC c
  have hc := b0c_sq_eq n hn
  obtain ⟨hc₀,hc₁⟩ := (b0Par_c_sq_mem n hn).1
  have hβ : 0 < β := by
    change 0 < 2-c^2*(c^2+1)
    nlinarith only [mul_pos (sub_pos.mpr hc₁) (by positivity : 0 < c^2+2)]
  let B := max N (Ca+2*Real.log 2+C/β+|Real.log (-uIn)|)
  let e := min (min eB eS) (min (min eA eL) (1/3184:ℝ))
  refine ⟨B,hN.trans_le (le_max_left _ _),e,
    lt_min (lt_min heB heS) (lt_min (lt_min heA heL) (by norm_num)),?_⟩
  intro V₀ hV₀ Ωb rb φb hBg hCentre eps he c' t X S RI a₀
  have hEps {e' : ℝ} (h : e ≤ e') : eps ∈ Ioo 0 (min e' (eps1 uIn)) :=
    ⟨he.1,he.2.trans_le (min_le_min h le_rfl)⟩
  have heTiny : eps ∈ Ioo (0:ℝ) (1/3184:ℝ) :=
    ⟨he.1,he.2.trans_le (min_le_of_left_le (min_le_of_right_le (min_le_right _ _)))⟩
  have he₁₆ : eps ≤ 1/16 := heTiny.2.le.trans (by norm_num)
  let ce := cEps c eps
  let a := ce^2
  let b := 1-a
  let m := firstStripIndex c eps
  let Q := firstStripPowerV c eps
  let P₀ := kM uIn t X
  let FP := fun p : ℝ × ℝ => (p.1,negativePowerChart b p.2)
  let P := FP '' S
  obtain ⟨ha₀,ha₁,hm₃,hmN,hWeight⟩ := HK eps ⟨he.1,heTiny.2.le.trans (by norm_num)⟩ uIn hu₁
  have hShift := (rrP_parameterShifts hc₀ hc₁ he.1.le he₁₆)
  have hce : ce ≠ 0 := sq_pos_iff.mp ((by norm_num : (0:ℝ) < 3/4).trans hShift.2.2.2.1)
  have hβe : β ≤ 2-alphaC ce := by
    have h := hShift.2.2.2.2.1
    have hProd := mul_le_mul h (show ce^2+1 ≤ c^2+1 from add_le_add h (le_refl 1))
      (by positivity : 0 ≤ ce^2+1) (sq_nonneg c)
    change 2-c^2*(c^2+1) ≤ 2-ce^2*(ce^2+1)
    linarith only [hProd]
  have hβe₀ := hβ.trans_le hβe
  have hm : 0 < m := by linarith only [hm₃]
  have hb : 0 < b := sub_pos.mpr ha₁
  have ht : t < 0 := uEps_neg he.1
  have hX : X < 0 := vCurveEps_neg c Λ eps t hΛ hce ht
  have hNeg (p : ℝ × ℝ) (hp : p ∈ S) : p.2 < 0 := hp.2.trans_lt hX
  let L := vCurveEps c Λ eps uIn
  obtain ⟨_,hLeft,hRight,_,hIn⟩ := HL' eps
    ⟨he.1,he.2.trans_le (min_le_of_left_le
      (min_le_of_right_le (min_le_of_left_le (min_le_right _ _))))⟩
  have hQL : StrictMonoOn Q (Iio 0) := negativePowerLabel_strictMono hm
  have hL : L < 0 := vCurveEps_neg c Λ eps _ hΛ hce hu.2
  have hLT : L < t := (hQL.lt_iff_lt hL ht).1 hLeft
  have htX : t < X := (hQL.lt_iff_lt ht hX).1 hRight
  have hLX : L < X := hLT.trans htX
  have hIdx : 1/(2*m) = b := by
    change 1/(2*(1/(2*b))) = b
    field_simp [hb.ne']
  have hPower (p : ℝ × ℝ) (hp : p ∈ S) : (FP p).2 = Q p.2 := by
    change -(-p.2)^b = -|p.2|^(1/(2*m))
    rw [abs_of_neg (hNeg p hp),hIdx]
  have hFibre : MapsTo (fun v => ((uIn,v) : ℝ × ℝ)) (Icc L X) S :=
    fun v hv => ⟨⟨le_rfl,hIn.le,hv.1,hv.2.trans hX.le⟩,hv.2⟩
  obtain ⟨δ,XL,Ωm,rm,φm,hMix,d,hMax,hI,hID,hCI,hTrace,hCover,hSD,hStrip,_,_,_,hMetric,hPoint,
    source,z₀,hz₀,hSource,hSourceI,hΩI,hrI,hφI,hH₀,hMap₀,_,_,hSmall₀,hFirst₀⟩ :=
    HB uIn (hCut (min_le_of_left_le (min_le_left _ _))) V₀ hV₀ Ωb rb φb hBg hCentre eps
      (hEps (min_le_of_left_le (min_le_left _ _)))
  have hRI : IsDoubleNullSolution 3 Λ RI d.lapse d.radius d.scalar :=
    Model2.isDoubleNullSolution_mono d.solution hID hI
  have hCone (v : ℝ) (hv : v ∈ Icc t X) : (t,v) ∈ RI :=
    ⟨hIn.le,le_rfl,hv.1,hv.2⟩
  have hConeV (v : ℝ) (hv : v ∈ Icc t X) : 0 < partialV d.domain d.radius (t,v) := by
    have hp := hCone v hv
    rw [← Model2.partialV_subset hID hI hp
      (d.solution.2.2.2.1.differentiableOn (by norm_num) _ (hID hp)),
      DoubleNull.partialV_congr hrI hp,← hSourceI,source.dRadius_eq hv]
    exact source.dRadius_pos v hv
  obtain ⟨side,hSideI,_,hrSide,_,hSideAnom,hSideF,hSideInv,hC23⟩ :=
    HS' uIn (hCut (min_le_of_left_le (min_le_right _ _))) V₀ hV₀ Ωb rb φb hBg hCentre eps
      (hEps (min_le_of_left_le (min_le_right _ _))) d hIn hCover (hSD.trans d.sub)
        hConeV (fun v hv => hTrace v (hCone v hv))
  obtain ⟨curve,_,_,_,_,_,_,_,hCurveAg,hCurveLow,_,_,_,_⟩ :=
    HA'' eps (hEps (min_le_of_right_le (min_le_of_left_le (min_le_left _ _))))
  have hPaper := (B0ChainB.paperChart_solutionAndPartialV hn hu.2 hV₀ hBg).1
  have hCurveP := (hCurveAg (paperLapse n Ωb) (fun p => rb (toUV n p)) (fun p => φb (toUV n p))
    d.lapse d.radius d.scalar hPaper hCentre hRI hCI (fun v hv => hTrace v (hCone v hv))).2.2.2.2.2.2
  have hScalarCurve (u : ℝ) (hu' : u ∈ Icc uIn t) :
      u ≤ vCurveEps c Λ eps u ∧
      |d.scalar (u,vCurveEps c Λ eps u)-(-ce*Real.log (-u)-2*ce*
        Real.log (1/2*(1+Real.sqrt (vCurveEps c Λ eps u/u))))| ≤
        Ca*|u|^(2-alphaC ce+alphaC ce/(2*ce^2)) := by
    obtain ⟨hp,hVal,_⟩ := hCurveLow.1 u hu'
    have huNeg := hu'.2.trans_lt ht
    have hvNeg := vCurveEps_neg c Λ eps u hΛ hce huNeg
    have hExp : alphaC ce/(2*ce^2) = (a+1)/2 := by
      change ce^2*(ce^2+1)/(2*ce^2) = (ce^2+1)/2
      field_simp [hce]
    have hRatio : |vCurveEps c Λ eps u|/|u| = vCurveEps c Λ eps u/u := by
      rw [abs_of_neg hvNeg,abs_of_neg huNeg,neg_div,div_neg,neg_neg]
    change |curve.phiEps (u,vCurveEps c Λ eps u)-
      (-ce*Real.log |u|-2*ce*Real.log ((1+Real.sqrt (|vCurveEps c Λ eps u|/|u|))/2))| ≤
        Ca*|u|^(2-alphaC ce+(a+1)/2) at hVal
    rw [hRatio,abs_of_neg huNeg] at hVal
    refine ⟨hp.2.2.1,?_⟩
    rw [← hCurveP hp,hExp]
    simpa only [abs_of_neg huNeg,div_eq_mul_inv,one_mul,mul_comm ((2:ℝ)⁻¹)] using hVal
  have hScalarU (p : ℝ × ℝ) (hp : p ∈ S) :
      abs (partialU S d.scalar p-ce/|p.1|) ≤ C*|p.1|^(1-alphaC ce) := by
    have h := (hPoint (FP p) (mem_image_of_mem FP hp)).1
    have hU := (negativePowerChart_partials hb hNeg hStrip.2.1 hp
      (hStrip.2.2.2.2.1.differentiableOn (by norm_num) p hp)).1
    change abs (partialU P (d.scalar ∘ (fun q => (q.1,negativePowerChart b⁻¹ q.2))) (FP p)
      -ce/|p.1|) ≤ C*|p.1|^(1-alphaC ce) at h
    rwa [hU] at h
  have hScalarValue := firstStrip_scalarValueFromCurveData hΛ he.1 hce ha₁ hu₁.1
    hC.le hCa.le (hStrip.2.2.2.2.1.of_le (by norm_num)) hScalarU hScalarCurve
  have hValue (v : ℝ) (hv : v ∈ Icc L X) : |d.scalar (uIn,v)| ≤ B := by
    have hRpow := Real.rpow_le_one (abs_nonneg uIn) hU₁ hβe₀.le
    have hRatio := div_le_div_of_nonneg_left hC.le hβ hβe
    have hCeAbs : |ce| ≤ 1 := by rw [← sq_le_sq₀ (abs_nonneg _) zero_le_one,sq_abs,one_pow]; exact ha₁.le
    have hTerm : |ce*Real.log (-uIn)| ≤ |Real.log (-uIn)| := by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) hCeAbs
    apply le_trans _ (le_max_right _ _)
    calc
      _ = |(d.scalar (uIn,v)+ce*Real.log (-uIn))-ce*Real.log (-uIn)| := by
        rw [add_sub_cancel_right]
      _ ≤ _ := (abs_sub _ _).trans (add_le_add (hScalarValue (uIn,v) (hFibre hv)) hTerm)
      _ ≤ _ := by
        have hProduct := (mul_le_of_le_one_right
          (div_nonneg hC.le hβe₀.le) hRpow).trans hRatio
        linarith only [hProduct]
  let E₀ := conePowerAnomaly source m
  let E := conePowerAnomaly side m
  let F₀ := renormalizedV E₀ (Q X)
  let F := renormalizedV E (Q X)
  let J₀ := Icc z₀ (Q X)
  let J := Icc (Q uIn) (Q X)
  let g := F ∘ Q
  let Z := fun p : ℝ × ℝ => (p.1,g p.2)
  let T := Z '' S
  let w := fun q : ℝ × ℝ => (q.1,outgoingPowerInverse m (Function.invFunOn F J q.2))
  let rhat := d.radius ∘ w
  let φhat := d.scalar ∘ w
  have hAgree v (hv : v ∈ Icc t X) : source.radiusEps (t,v) = side.radiusEps (t,v) :=
    (hrI (hCone v hv)).symm.trans (hrSide (hCone v hv))
  have hz : Q uIn < Q t := hQL hu.2 ht hIn
  obtain ⟨_,hFCont,hFMono⟩ := rr64b2Sides_coneChartOrder side hX hm hz.le
  obtain ⟨hE₀Cont,_,hF₀Mono⟩ := rr64b2Sides_coneChartOrder source hX hm hz₀.le
  obtain ⟨_,hSameF,_⟩ := firstStrip_powerAnomalyAgreement (A := z₀) source side hm hX
    (show z₀ < -|t|^(1/(2*m)) from hz₀) hAgree
  have hQCont : Continuous Q := (continuous_abs.rpow_const (fun _ => Or.inr (by positivity))).neg
  have hPS : MapsTo Prod.snd S (Icc uIn X) := fun p hp => ⟨(d.sub (hSD hp)).1.trans
    (d.sub (hSD hp)).2.2.1,hp.2⟩
  have hQMap : MapsTo Q (Icc uIn X) J := fun v hv =>
    ⟨hQL.monotoneOn hu.2 (hv.2.trans_lt hX) hv.1,hQL.monotoneOn (hv.2.trans_lt hX) hX hv.2⟩
  have hg : StrictMonoOn g (Icc uIn X) :=
    hFMono.comp (hQL.mono fun _ hv => hv.2.trans_lt hX) hQMap
  have hgC : ContinuousOn g (Icc uIn X) := hFCont.comp hQCont.continuousOn hQMap
  have hLIn : uIn ≤ L := (hPS (hFibre ⟨le_rfl,hLX.le⟩)).1
  have hIIncl : Icc L X ⊆ Icc uIn X := Icc_subset_Icc hLIn le_rfl
  have hInv (p : ℝ × ℝ) (hp : p ∈ S) : w (Z p) = p := hSideInv p hp
  let Z₀ := fun q : ℝ × ℝ => (q.1,F₀ q.2)
  let T₀ := Z₀ '' P
  let w₀ := fun q : ℝ × ℝ => (q.1,negativePowerChart b⁻¹ (Function.invFunOn F₀ J₀ q.2))
  let r₀ := d.radius ∘ w₀
  let φ₀ := d.scalar ∘ w₀
  have hMem₀ (p : ℝ × ℝ) (hp : p ∈ S) : Q p.2 ∈ J₀ := by
    rw [← hPower p hp]
    exact hMap₀ (mem_image_of_mem FP hp)
  have hFAt (p : ℝ × ℝ) (hp : p ∈ S) : F₀ (Q p.2) = F (Q p.2) :=
    hSameF (hMem₀ p hp)
  have hZ (p : ℝ × ℝ) (hp : p ∈ S) : Z₀ (FP p) = Z p :=
    Prod.ext rfl ((congrArg F₀ (hPower p hp)).trans (hFAt p hp))
  have hT : T₀ = T := by
    rw [show T₀ = (Z₀ ∘ FP) '' S from image_image _ _ _]
    exact image_congr hZ
  have hInv₀ (p : ℝ × ℝ) (hp : p ∈ S) : w₀ (Z p) = p := by
    rw [← hZ p hp]
    refine Prod.ext rfl ?_
    change negativePowerChart b⁻¹ (Function.invFunOn F₀ J₀ (F₀ (FP p).2)) = p.2
    have hFM₀ : StrictMonoOn F₀ J₀ := hF₀Mono
    have hq : (FP p).2 ∈ J₀ := hMap₀ (mem_image_of_mem FP hp)
    rw [hFM₀.injOn.leftInvOn_invFunOn hq]
    exact negativePowerChart_inverse hb.ne' (hNeg p hp)
  have hR : EqOn rhat r₀ T := by
    rintro _ ⟨p,hp,rfl⟩
    exact congrArg d.radius ((hInv p hp).trans (hInv₀ p hp).symm)
  have hΦ : EqOn φhat φ₀ T := by
    rintro _ ⟨p,hp,rfl⟩
    exact congrArg d.scalar ((hInv p hp).trans (hInv₀ p hp).symm)
  have hFirst (p : ℝ × ℝ) (hp : p ∈ S) :
      let U := |p.1|
      let W := |g p.2|
      |rhat (Z p)-U/2| ≤ Cr*U^(a+2) ∧ |partialU T rhat (Z p)+1/2| ≤ Cu*U^2 ∧
      lo'*(U^(a+2)+W^(2*m-1)) ≤ partialV T rhat (Z p) ∧
      |partialV T φhat (Z p)| ≤ C₁*(W^(m-1)*U^(-(1/2):ℝ)+U^(a+1)) := by
    intro Uq Wq
    have hzq : Z p ∈ T := mem_image_of_mem Z hp
    obtain ⟨_,_,hr,hu,_,hv,_,_,hφ,_⟩ := hFirst₀ (FP p) (mem_image_of_mem FP hp)
    change |r₀ (Z₀ (FP p))-Uq/2| ≤ Cr*Uq^(a+2) at hr
    change |partialU T₀ r₀ (Z₀ (FP p))+1/2| ≤ Cu*Uq^2 at hu
    change (lo'*(Uq^(a+2)+|(Z₀ (FP p)).2|^(2*m-1)) ≤ partialV T₀ r₀ (Z₀ (FP p)) ∧ _) at hv
    change |partialV T₀ φ₀ (Z₀ (FP p))| ≤
      C₁*(|(Z₀ (FP p)).2|^(m-1)*Uq^(-(1/2):ℝ)+Uq^(a+1)) at hφ
    rw [hZ p hp] at hr hu hv hφ
    rw [hT] at hu hv hφ
    rw [hR hzq,DoubleNull.partialU_congr hR hzq,DoubleNull.partialV_congr hR hzq,
      DoubleNull.partialV_congr hΦ hzq]
    exact ⟨hr,hu,hv.1,hφ⟩
  have hSlope (p : ℝ × ℝ) (hp : p ∈ S) : 0 < partialV S d.radius p := by
    have hq := (hMetric (FP p) (mem_image_of_mem FP hp)).2.1.1
    have heq := (negativePowerChart_partials hb hNeg hStrip.2.1 hp
      (hStrip.2.2.2.1.differentiableOn (by norm_num) p hp)).2
    rw [heq] at hq
    have hTime := hp.1.2.1.trans_lt ht
    have hPos := (mul_pos hlo (add_pos_of_pos_of_nonneg
      (Real.rpow_pos_of_pos (abs_pos.mpr hTime.ne) _)
      (Real.rpow_nonneg (abs_nonneg _) _))).trans_le hq
    exact pos_of_mul_pos_right hPos (inv_nonneg.mpr
      (mul_nonneg hb.le (Real.rpow_nonneg (neg_nonneg.mpr (hNeg p hp).le) _)))
  let R := fun v => d.radius (uIn,v)
  let Pφ := fun v => d.scalar (uIn,v)
  have hr : ContDiffOn ℝ 3 R (Icc L X) :=
    (hStrip.2.2.2.1.of_le (by norm_num)).comp (contDiffOn_const.prodMk contDiffOn_id) hFibre
  have hφ : ContDiffOn ℝ 3 Pφ (Icc L X) :=
    hStrip.2.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) hFibre
  have hrV (v : ℝ) (hv : v ∈ Icc L X) : 0 < derivWithin R (Icc L X) v := by
    have hj : HasDerivWithinAt R (partialV S d.radius (uIn,v)) (Icc L X) v :=
      (hStrip.2.2.2.1.differentiableOn (by norm_num) _ (hFibre hv)).hasFDerivWithinAt.comp_hasDerivWithinAt v
        (((hasDerivAt_const v uIn).prodMk (hasDerivAt_id v)).hasDerivWithinAt) hFibre
    rw [hj.derivWithin (uniqueDiffOn_Icc hLX v hv)]
    exact hSlope _ (hFibre hv)
  have hBound := firstStrip_bondiConeTransfer hLT htX hFibre (hg.mono hIIncl) (hgC.mono hIIncl)
    hr hφ hrV hInv hValue
  have hBfull := hBound (by
    intro v hv hvs
    let p : ℝ × ℝ := (uIn,v)
    let O := if v < t then Iio t else Ioi t
    let D := Z '' (S ∩ Prod.snd ⁻¹' O)
    have hp := hFibre hv
    have hO : O = Iio t ∨ O = Ioi t := by
      by_cases hh : v < t
      · exact Or.inl (ite_eq_left hh)
      · exact Or.inr (ite_eq_right hh)
    have hOSide : S ∩ Prod.snd ⁻¹' O = S ∩ Prod.snd ⁻¹' Iio t ∨
        S ∩ Prod.snd ⁻¹' O = S ∩ Prod.snd ⁻¹' Ioi t := by
      rcases hO with h | h
      · exact Or.inl (congrArg (fun Y => S ∩ Prod.snd ⁻¹' Y) h)
      · exact Or.inr (congrArg (fun Y => S ∩ Prod.snd ⁻¹' Y) h)
    obtain ⟨_,_,_,_,hPartial⟩ := rr64b2Sides_correctedOpenRestriction hPS
      (show t ∈ Icc uIn X from ⟨hIn.le,htX.le⟩) hg hOSide
    obtain ⟨hDSol,_⟩ := rr64b2Sides_prescribedSideSolution side hX hm hStrip hNeg
      (rr64b2Sides_physicalInterior hΛ he.1 hIn hShift.2.2.2.1.le ha₁) hz
      (fun p hp => hQMap (hPS hp)) O hO
    have hrVSide : ∀ q ∈ D, partialV D rhat q ≠ 0 := by
      rintro _ ⟨q,hq,rfl⟩
      rw [(hPartial rhat (Z q) (mem_image_of_mem Z hq)).2.1]
      have hqNeg := hq.1.1.2.1.trans_lt ht
      exact ((mul_pos hLo (add_pos_of_pos_of_nonneg
        (Real.rpow_pos_of_pos (abs_pos.mpr hqNeg.ne) _)
        (Real.rpow_nonneg (abs_nonneg _) _))).trans_le (hFirst q hq.1).2.2.1).ne'
    refine ⟨hDSol.2.1,hDSol.2.2.2.1,hDSol.2.2.2.2.1,hrVSide,?_⟩
    intro j hj hj₃
    have hpD : Z p ∈ D := by
      apply mem_image_of_mem Z
      refine ⟨hp,?_⟩
      change v ∈ O
      rcases hvs.lt_or_gt with h | h
      · rw [show O = Iio t from ite_eq_left h]
        exact h
      · rw [show O = Ioi t from ite_eq_right (not_lt_of_ge h.le)]
        exact h
    have hgNeg : g v < 0 := (hg.monotoneOn (hPS hp) ⟨hLIn.trans hLX.le,le_rfl⟩ hv.2).trans_lt
      (show g X < 0 by
        change renormalizedV E (Q X) (Q X) < 0
        rw [rrF1ChDef_normalization]
        exact neg_lt_zero.mpr (Real.rpow_pos_of_pos (abs_pos.mpr hX.ne) _))
    have hW₀ := rrF1ChDef_comparability (show Q X ≤ 0 from
      neg_nonpos.mpr (Real.rpow_nonneg (abs_nonneg _) _)) (hMem₀ p hp) hE₀Cont
      (fun x hx => (hSmall₀ x hx).1)
    have hW : |g v| ≤ 2*|Q v| := by
      have h := hW₀.2
      change |F₀ (Q v)| ≤ 2*|Q v| at h
      rw [hFAt p hp] at h
      exact h
    have hW₁ := (HW hc heTiny (hCut (min_le_of_right_le (min_le_of_left_le
      (min_le_of_left_le (min_le_left _ _))))) p hp (g v) hgNeg hW).2.2.2.2.2.2.1
    obtain ⟨hWPos,hWSize,hWT⟩ := hWeight p hp |g v| (abs_nonneg _) hW
    obtain ⟨hrErr,hru,hrv,hφv⟩ := hFirst p hp
    have hRSize := HR hU₀ hUR' ha₀ hrErr hru
    rw [← (hPartial rhat (Z p) hpD).2.1] at hrv
    rw [← (hPartial φhat (Z p) hpD).2.1] at hφv
    obtain ⟨hr₂,hφ₂,_,_,_,_,_,_,hr₃,hφ₃,_,_⟩ := hC23 p hp hvs
    have hLt : κ*|uIn| ≤ rhat (Z p) := (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)).trans
      (by simpa only [div_eq_mul_inv,one_mul,mul_comm] using hRSize.1)
    have hVLower := (mul_le_mul_of_nonneg_right (min_le_right (1/4:ℝ) lo')
      (by positivity : 0 ≤ |uIn|^(a+2)+|g v|^(2*m-1))).trans hrv
    have widen {x y C' : ℝ} (h : x ≤ C'*y) (hC' : C' ≤ C₂) (hy : 0 ≤ y) : x ≤ C₂*y :=
      h.trans (mul_le_mul_of_nonneg_right hC' hy)
    obtain ⟨h1,h2,h3⟩ := HN ha₀ ha₁.le hm₃ (abs_pos.mpr hgNeg.ne) hW₁ hWPos hWSize hWT
      hDSol.2.1 (hDSol.2.2.2.1.of_le (by norm_num)) hDSol.2.2.2.2.1 hrVSide hpD
      hLt hVLower (widen hφv (le_max_left _ _) (by positivity))
      (widen hr₂ (le_max_right _ _) (by positivity))
      (widen hr₃ (le_max_right _ _) (by positivity))
      (widen hφ₂ (le_max_right _ _) (by positivity))
      (widen hφ₃ (le_max_right _ _) (by positivity))
    interval_cases j
    · exact h1.trans (le_max_left _ _)
    · exact h2.trans (le_max_left _ _)
    · exact h3.trans (le_max_left _ _))
  have hMono : StrictMonoOn R (Icc L X) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) hr.continuousOn
      (fun v hv => ((hr.differentiableOn (by norm_num) v (interior_subset hv)).hasDerivWithinAt).mono
        interior_subset)
      (fun v hv => hrV v (interior_subset hv))
  have hImage := hr.continuousOn.image_Icc_of_monotoneOn hLX.le hMono.monotoneOn
  have hJet := (firstStrip_canonicalBondiCone (c := c) (Λ := Λ) (eps := eps)
    (uIn := uIn) (u := uIn) ⟨le_rfl,hIn.le⟩ hLX hX.le hStrip hSlope).2.2
  refine ⟨δ,XL,Ωm,rm,φm,hMix,d,hMax,hCover,hTrace,hStrip,hMono,?_,?_,?_⟩
  · rw [hImage]
    exact hBfull.1
  · rw [hImage]
    exact hBfull.2
  · intro v hv j hj
    have hEq := hJet j hj v hv
    change iteratedDerivWithin j (Pφ ∘ Function.invFunOn R (Icc L X))
      (R '' Icc L X) (R v) = ((radial S d.radius)^[j] d.scalar) (uIn,v) at hEq
    rw [hImage] at hEq
    rw [← hEq]
    exact hBfull.2 j hj _ (hImage ▸ mem_image_of_mem R hv)

end CriticalCollapse.EpsChainB
