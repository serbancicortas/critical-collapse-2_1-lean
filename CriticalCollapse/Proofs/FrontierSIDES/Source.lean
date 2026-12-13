module

public import CriticalCollapse.Proofs.FrontierSIDES.MatchingAssembly
public import CriticalCollapse.Proofs.FrontierSIDES.EndpointRows
public import CriticalCollapse.Proofs.FrontierSIDES.MatchingScalar
public import CriticalCollapse.Proofs.FrontierW74.C23FibreAssembly
public import CriticalCollapse.Proofs.FrontierW74.FirstOrderSideRows
public import CriticalCollapse.Proofs.FrontierW74.MatchingBackground
public import CriticalCollapse.Proofs.FrontierW74.MatchingSlabAgreement
public import CriticalCollapse.Proofs.FrontierW74.SideRectangles
public import CriticalCollapse.Proofs.FrontierW74.SourceLabelWeights
public import CriticalCollapse.Proofs.FrontierRR.FirstStripWeight
public import CriticalCollapse.Proofs.RrChainA.ParameterSource
public import CriticalCollapse.Proofs.RrChainB.ChartInheritedRange
public import CriticalCollapse.Proofs.RrChainB.CurveConstructedContract
public import CriticalCollapse.Proofs.RrChainB.FirstStripConstructedContract
public import CriticalCollapse.Proofs.RrChainC.MatchingCurveClosed
public import CriticalCollapse.Proofs.RiiOwnerC.RegionIIExistenceProof

@[expose] public section

namespace CriticalCollapse.FrontierSIDES

open Set NCData Elem B0 B0x287 GammaCe Geom GarfEight Ri211 Rrx294 RrChainA RrChainB RrChainC
  EpsChainB FrontierW74 Prio12 Gcc258 LocRi191 DoubleNull

/-- Graph node RR-64-B2-SIDES (C23 §§2–3). A common coefficient for
the matching values and the bulk also works for the first-order rows. -/
private theorem rr64b2Sides_increaseFirstOrderCoefficient
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {M B a c α m X W T : ℝ}
    {p : ℝ × ℝ} (hMB : M ≤ B) (hX : 0 ≤ X) :
    let L := fun p => Real.log (Ω p)
    X/4 ≤ r p ∧ |r p| ≤ M*X ∧ |r p-X/2| ≤ M*X^(a+2) ∧
    |Ω p| ≤ M*X^a ∧ |partialU D r p| ≤ M ∧ |partialU D L p| ≤ M*X⁻¹ ∧
    |partialV D r p| ≤ M*(X^(a+2)+|W|^(2*m-1)) ∧
    |partialU D φ p| ≤ M*X⁻¹ ∧ |partialU D φ p-c/X| ≤ M*X^(1-α) ∧
    |partialV D φ p| ≤ M*(|W|^(m-1)*X^(-(1/2):ℝ)+X^(a+1)) ∧
    |partialU D (partialV D φ) p| ≤ M*(|W|^(m-1)*X^(-(3/2):ℝ)+X^a) ∧
    |partialV D L p| ≤ M*(X^(a+1)+|W|^(m-1)*|T|^(-(1/2):ℝ)) →
    X/4 ≤ r p ∧ |r p| ≤ B*X ∧ |r p-X/2| ≤ B*X^(a+2) ∧
    |Ω p| ≤ B*X^a ∧ |partialU D r p| ≤ B ∧ |partialU D L p| ≤ B*X⁻¹ ∧
    |partialV D r p| ≤ B*(X^(a+2)+|W|^(2*m-1)) ∧
    |partialU D φ p| ≤ B*X⁻¹ ∧ |partialU D φ p-c/X| ≤ B*X^(1-α) ∧
    |partialV D φ p| ≤ B*(|W|^(m-1)*X^(-(1/2):ℝ)+X^(a+1)) ∧
    |partialU D (partialV D φ) p| ≤ B*(|W|^(m-1)*X^(-(3/2):ℝ)+X^a) ∧
    |partialV D L p| ≤ B*(X^(a+1)+|W|^(m-1)*|T|^(-(1/2):ℝ)) := by
  intro L ⟨rLo,rHi,rErr,ΩHi,ru,Lu,rv,pu,puErr,pv,puv,Lv⟩
  have scale {x s : ℝ} (hs : 0 ≤ s) (hx : x ≤ M*s) : x ≤ B*s :=
    hx.trans (mul_le_mul_of_nonneg_right hMB hs)
  exact ⟨rLo,scale hX rHi,scale (by positivity) rErr,scale (by positivity) ΩHi,ru.trans hMB,
    scale (by positivity) Lu,scale (by positivity) rv,scale (by positivity) pu,
    scale (by positivity) puErr,scale (by positivity) pv,scale (by positivity) puv,scale (by positivity) Lv⟩

/-- Graph node RR-64-B2-SIDES (RR-64-B-C23 §1.3 and RR64B-CLOSE §2.5).
All C23 rows hold on the two open sides of the first strip of the
prescribed mixed development, with a parameter-only coefficient. -/
theorem rr64b2Sides_source {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ M > 0, ∀ eta ∈ Ioc (0:ℝ) ((6*(n:ℝ)-1)/(160*(n:ℝ)^2)),
    ∃ U > 0, ∃ e > 0,
    ∀ uIn ∈ Ico (-U) 0, ∀ V₀ > 0,
    ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog (b0c n))
        (paperLapse n Ωb) (fun p => rb (toUV n p)) (fun p => φb (toUV n p)) →
    ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)), uIn ≤ uEps eps →
      let c := b0c n
      let t := uEps eps
      let d := cEps c eps
      let a := d^2
      let m := firstStripIndex c eps
      let S := firstStrip c Λ uIn eps
      let I := regionIEps uIn t c Λ eps
      let X := epsilonSeam c Λ eps
      let P₀ := kM uIn t X
      let a₀ := phiCenterLog d
      ∃ (η : ℝ) (XL : ℝ → ℝ × ℝ × ℝ) (Ωm rm φm : ℝ × ℝ → ℝ),
        MixedData 3 Λ uIn t X η a₀ XL Ωm rm φm ∧
      ∃ dev : BackwardDevelopment 3 Λ P₀ (dataM uIn t X)
        centerLine a₀ (fun p => Real.exp (mixedDatum t a₀ XL p).2.1)
        (fun p => (mixedDatum t a₀ XL p).1) (fun p => (mixedDatum t a₀ XL p).2.2),
        IsMaximalBackwardDevelopment dev ∧ P₀ ⊆ dev.domain ∧
        S ⊆ dev.domain ∧ I ⊆ dev.domain ∧
        HasCenterData I a₀ dev.lapse dev.radius dev.scalar ∧
        (∀ v, (t,v) ∈ I → dev.radius (t,v) = rb (toUV n (t,v)) ∧
          dev.scalar (t,v) = (1-eps)*φb (toUV n (t,v))) ∧
      ∃ source : NonCollapsingSolutionData t X eps Λ,
        source.domainEps = I ∧ EqOn dev.lapse source.OmegaEpsSq I ∧
        EqOn dev.radius source.radiusEps I ∧ EqOn dev.scalar source.phiEps I ∧
        let q := 1/(2*m)
        let Q := firstStripPowerV c eps
        let E := conePowerAnomaly source m
        let F := renormalizedV E (Q X)
        let g := F ∘ Q
        let J := Icc (Q uIn) (Q X)
        let inv := Function.invFunOn F J
        let w := fun p : ℝ × ℝ => (p.1,outgoingPowerInverse m (inv p.2))
        let r := dev.radius ∘ w
        let φ := dev.scalar ∘ w
        let Ω := fun p => dev.lapse (w p)/(q*(-(w p).2)^(q-1)*Real.exp (E (inv p.2)))
        let L := fun p => Real.log (Ω p)
        ∀ p ∈ S, p.2 ≠ t →
          let side := S ∩ Prod.snd ⁻¹' (if p.2 < t then Iio t else Ioi t)
          let T := (fun p : ℝ × ℝ => (p.1,g p.2)) '' side
          let dU := partialU T
          let dV := partialV T
          let z := (p.1,g p.2)
          let U := |p.1|
          let W := |z.2|
          let B := |inverseEpsilonCurve c Λ eps p.2|
          |dV (dV r) z| ≤ M*(U^(2*a+3)+U^(a+2)*W^(m-1)*B^(-(1/2):ℝ)+W^(2*m-2)) ∧
          |Real.sqrt (r z)*dV (dV φ) z| ≤ M*(W^(m-2)+U^(2*a+5/2)) ∧
          |dU (dV (dV φ)) z| ≤ M*(U^(-(3/2):ℝ)*W^(m-2)+U^(2*a+1)) ∧
          |dU (dV L) z| ≤ M*(U^a+W^(m-1)*U^(-(3/2):ℝ)) ∧
          |dU (dU (dV r)) z| ≤ M*U^a ∧
          |dU (dV (dV r)) z| ≤ M*(U^(2*a+2)+U^(a+1)*W^(m-1)*B^(-(1/2):ℝ)) ∧
          |dU (dV (dV L)) z| ≤ M*(U^(2*a+1)+U^(-(3/2):ℝ)*W^(m-2)) ∧
          |dV (dV L) z| ≤ M*(U^(2*a+2)+W^(m-2)*B^(-(1/2):ℝ)) ∧
          |dV (dV (dV r)) z| ≤ M*(U^(3*a+4)+U^(a+2)*W^(m-2)*B^(-(1/2):ℝ)+W^(2*m-3)) ∧
          |Real.sqrt (r z)*dV (dV (dV φ)) z| ≤
            M*(U^(3*a+7/2)+W^(m-3)+W^(m-2)*B^(-(1/2):ℝ)*U^(a+3/2)) ∧
          |dV (dV (dV L)) z| ≤ M*(U^(3*a+3)+W^(m-2)*B^(-(1/2):ℝ)+W^(m-3)*U^(-(1/2):ℝ)) ∧
          |dV (dV (dV (dV r))) z| ≤ M*(U^(4*a+5)+U^(a+2)*W^(m-2)*B^(-(1/2):ℝ)+W^(m-3)) := by
  obtain ⟨UB,hUB,eB,heB,_,_,_,_,_,Cr,hCr,Cu,hCu,lo,hlo,hi,hhi,C₁,hC₁,B₁,hB₁,_,_,HB⟩ :=
    rr64B1_constructedSourceContract hn hΛ 0 le_rfl
  obtain ⟨UT,hUT,eT,heT,CT,hCT,HT⟩ := rrF1T2_matchingCurveClosed hn hΛ 1 ⟨zero_lt_one,le_rfl⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,Cφ,hCφ,_,_,_,_,_,_,_,_,HA₀⟩ := rr64A_constructedSourceContract hn hΛ
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,UA,hUA,eA,heA,HA⟩ := HA₀ 1 ⟨zero_lt_one,le_rfl⟩
  obtain ⟨UE,hUE,eE,heE,HE⟩ := rr64b2Sides_matchingFieldsAndChart hn hΛ
  obtain ⟨UW,hUW,KW,hKW,HW⟩ := rr64b2Sides_sourceLabelWeights hn hΛ
  obtain ⟨UH,hUH,_,HH⟩ := rr64B1_pointwiseRadiusComparisons hCr.le hCu.le
  obtain ⟨CH,hCH,HCH⟩ := rrF1T2_matchingCurveChartFibre hn hΛ
  let Hi := 2*(2:ℝ)^(2*(n:ℝ))*hi
  let Lo := lo/(2*(2:ℝ)^(2*(n:ℝ)))
  let B' := 2*B₁*(2:ℝ)^(n:ℝ)
  have hHi : 0 < Hi := by dsimp only [Hi]; positivity
  have hLo : 0 < Lo := by dsimp only [Lo]; positivity
  have hB' : 0 < B' := by dsimp only [B']; positivity
  have hN : (3:ℝ) ≤ n := by
    have : (4:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  obtain ⟨Bfirst,hBfirst,Hfirst⟩ :=
    rr64b2Sides_firstOrderFromCorrectedB1 hCr.le hCu.le hHi.le hC₁.le hB'.le hN
  let K := KW+CH
  have hK : 0 < K := add_pos hKW hCH
  have hKWK : KW ≤ K := le_add_of_nonneg_right hCH.le
  have hCHK : CH ≤ K := le_add_of_nonneg_left hKW.le
  let C := 1+CT+Cφ+2*Cφ*K
  have hC : 0 < C := by dsimp only [C]; positivity
  have hCTC : CT ≤ C := by dsimp only [C]; linarith only [hCφ,mul_nonneg (by positivity : 0 ≤ 2*Cφ) hK.le]
  have hCφC : Cφ ≤ C := by dsimp only [C]; linarith only [hCT,mul_nonneg (by positivity : 0 ≤ 2*Cφ) hK.le]
  have hRawC : 2*Cφ*K ≤ C := by dsimp only [C]; linarith only [hCT,hCφ]
  let Btrace := 8*(1+4*K+2*K^2)*C+Cr
  let Bφ := C+2*C^2*K
  let BΩ := 4*(1+2*K)*C
  let Bsigned := Btrace+12*Btrace*8*(n:ℝ)^3*K
  let labelFactor := (2:ℝ)^(2*(n:ℝ))
  let B := Bfirst+Bφ*labelFactor+BΩ*labelFactor+Bsigned+C
  have hBφ : 0 < Bφ := by dsimp only [Bφ]; positivity
  have hBΩ : 0 < BΩ := by dsimp only [BΩ]; positivity
  have hBsigned : 0 < Bsigned := by dsimp only [Bsigned,Btrace]; positivity
  have hBφLabel : 0 < Bφ*labelFactor := by dsimp only [labelFactor]; positivity
  have hBΩLabel : 0 < BΩ*labelFactor := by dsimp only [labelFactor]; positivity
  have hB : 1 ≤ B := by dsimp only [B]; linarith only [hBfirst,hBφLabel,hBΩLabel,hBsigned,hC]
  obtain ⟨M,hM,HM⟩ := rr64b2Sides_allFibreRows (Λ := Λ) hN hK.le hB (by norm_num : (0:ℝ) ≤ 8)
  refine ⟨M,hM,?_⟩
  intro eta hEta
  obtain ⟨UP,hUP,_,_,_,_,_,_,_,eP,_,HP⟩ := rrP_source hn hΛ hEta.1
  let uA := ((2:ℝ)^(33/20:ℝ)*curveCoeffEps (Real.sqrt ((2*(n:ℝ)-1)/(2*(n:ℝ)))) Λ 0)^(-4/7:ℝ)
  let UR := rr63RegionICutoff hn hΛ
  have huA : 0 < uA := (rr64A_sourceCurveCutoff hn hΛ).1
  have hUR : 0 < UR := (Classical.choose_spec (rrF1ChDef_uniformRegionIAnomaly hn hΛ)).1
  let e₀ := min (1/16:ℝ) (1/(16*(1+|Real.log |Λ|/Real.log 4|)))
  have he₀ : 0 < e₀ := by dsimp only [e₀]; positivity
  have hePar : 0 < min eP e₀ := (HP e₀ he₀).1
  let U := min (min (min UB UA) (min UT UE)) (min (min (min UW UH) (min UR UP)) (min (1/2) uA))
  let e := min (min eB eA) (min (min eT eE) (min eP e₀))
  refine ⟨U,lt_min (lt_min (lt_min hUB hUA) (lt_min hUT hUE))
    (lt_min (lt_min (lt_min hUW hUH) (lt_min hUR hUP)) (lt_min (by norm_num) huA)),
    e,lt_min (lt_min heB heA) (lt_min (lt_min heT heE) hePar),?_⟩
  intro uIn hu V₀ hV₀ Ωb rb φb hSb hCb eps he hIn c t d a m S I X P₀ a₀
  have hCut {U' : ℝ} (hh : U ≤ U') : uIn ∈ Ico (-U') 0 :=
    ⟨(neg_le_neg hh).trans hu.1,hu.2⟩
  have hEps {e' : ℝ} (hh : e ≤ e') : eps ∈ Ioo (0:ℝ) (min e' (eps1 uIn)) :=
    ⟨he.1,he.2.trans_le (min_le_min hh le_rfl)⟩
  have hU₁ : U ≤ 1/2 := min_le_of_right_le (min_le_of_right_le (min_le_left _ _))
  have hUa : U ≤ uA := min_le_of_right_le (min_le_of_right_le (min_le_right _ _))
  have hUS : U ≤ min 1 uA := le_min (hU₁.trans (by norm_num)) hUa
  have hUC : U ≤ min UR (min 1 uA) :=
    le_min (min_le_of_right_le (min_le_of_left_le (min_le_of_right_le (min_le_left _ _)))) hUS
  have heCut : eps ∈ Ioo (0:ℝ) (min e₀ (eps1 uIn)) :=
    hEps (min_le_of_right_le (min_le_of_right_le (min_le_right _ _)))
  have heCut' : eps ∈ Ioc (0:ℝ) e₀ := ⟨he.1,heCut.2.le.trans (min_le_left _ _)⟩
  have he16 : eps ≤ 1/16 := heCut'.2.trans (min_le_left _ _)
  have heTiny : eps ∈ Ioo (0:ℝ) (1/3184:ℝ) := by
    have hParCut : e ≤ min eP e₀ := min_le_of_right_le (min_le_right _ _)
    have hN₄ : (4:ℝ) ≤ n := by exact_mod_cast hn
    have hGrid : (1:ℝ)/(200*(n:ℝ)^2) ≤ 1/3184 :=
      one_div_le_one_div_of_le (by norm_num) (by nlinarith only [hN₄,sq_nonneg ((n:ℝ)-4)])
    exact ⟨he.1,he.2.trans_le ((min_le_left _ _).trans
      (hParCut.trans ((HP e₀ he₀).2.2.1.trans hGrid)))⟩
  have hc : c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) := b0c_sq_eq n hn
  have ht : t < 0 := uEps_neg he.1
  have hu' : -1 < uIn := by linarith only [hu.1,hU₁]
  have hIn' : uIn < t :=
    ((bn01_between_iff hu.2 hu' he.1).2 (he.2.trans_le (min_le_right _ _))).1
  obtain ⟨hcL,hcH⟩ := rrP_sourceParameterBounds hn hc
  have hShift := rrP_parameterShifts hcL hcH he.1.le he16
  have ha₀ : 3/4 ≤ a := hShift.2.2.2.1.le
  have ha₁ : a < 1 := hShift.2.2.2.2.1.trans_lt hcH
  have hd : d ≠ 0 := sq_pos_iff.mp ((by norm_num : (0:ℝ) < 3/4).trans_le ha₀)
  have hd₁ : |d| ≤ 1 := by rw [← sq_le_sq₀ (abs_nonneg _) zero_le_one,sq_abs,one_pow]; exact ha₁.le
  have hX : X < 0 := vCurveEps_neg c Λ eps t hΛ hd ht
  obtain ⟨hm₀,hmN,_,hα,_⟩ := rr64b2Sides_realIndexMargins hn hc he.1.le heTiny.2.le
  have hm : 3 ≤ m := by linarith only [hm₀]
  have hmpos : 0 < m := by linarith only [hm]
  have hα₀ : (13/8:ℝ) ≤ alphaC d := by change 13/8 ≤ a*(a+1); linarith only [hα]
  let k := 1-a
  have hk : 0 < k := sub_pos.mpr ha₁
  have hqk : 1/(2*m) = k := by
    change 1/(2*(1/(2*(1-a)))) = 1-a
    field_simp [hk.ne']
  have hidx : 2*m*a = 2*m-1 := by
    have h : 2*m*(1-a) = 1 := by
      change 2*(1/(2*(1-a)))*(1-a) = 1
      field_simp [show 1-a ≠ 0 from hk.ne']
    linarith only [h]
  have huB := hCut (min_le_of_left_le (min_le_of_left_le (min_le_left _ _)) : U ≤ UB)
  have huT := hCut (min_le_of_left_le (min_le_of_right_le (min_le_left _ _)) : U ≤ UT)
  have huE := hCut (min_le_of_left_le (min_le_of_right_le (min_le_right _ _)) : U ≤ UE)
  have huA' := hCut (le_min (min_le_of_left_le (min_le_of_left_le (min_le_right _ _))) hUa)
  have huW := hCut (min_le_of_right_le (min_le_of_left_le (min_le_of_left_le (min_le_left _ _))) : U ≤ UW)
  have hUH' : U ≤ UH := min_le_of_right_le (min_le_of_left_le (min_le_of_left_le (min_le_right _ _)))
  obtain ⟨η,XL,Ωm,rm,φm,hMix,dev,hMax,hI,hID,hCI,hData,hCover,hSD,hStrip,_,_,_,_,_,
    source,z₀,hz₀,hSource,hSourceI,hΩI,hrI,hφI,hH₀,hMap₀,hUnique₀,hEnd₀,hSmall₀,hFirst₀⟩ :=
    HB uIn huB V₀ hV₀ Ωb rb φb hSb hCb eps (hEps (min_le_of_left_le (min_le_left _ _)))
  change BackwardDevelopment 3 Λ P₀ (dataM uIn t X)
    centerLine a₀ (fun p => Real.exp (mixedDatum t a₀ XL p).2.1)
    (fun p => (mixedDatum t a₀ XL p).1) (fun p => (mixedDatum t a₀ XL p).2.2) at dev
  obtain ⟨curve,hCurveD,hCurveI,hCurveC,hCurveIC,hT2,_⟩ :=
    HT c hc uIn huT eps (hEps (min_le_of_right_le (min_le_of_left_le (min_le_left _ _))))
  obtain ⟨_,_,HA'⟩ := HA uIn huA'
  obtain ⟨curveA,hCurveAD,hCurveAI,_,_,_,hCurveAC,hCurveAIC,_,hAChart,_⟩ :=
    HA' c hc eps (hEps (min_le_of_left_le (min_le_right _ _)))
  have hSC : HasCenterData I a₀ source.OmegaEpsSq source.radiusEps source.phiEps :=
    RiiOwnerA.riiBc_centerData_congr hΩI.symm hrI.symm hφI.symm hCI
  have hData' (v : ℝ) (hv : (t,v) ∈ I) :
      source.radiusEps (t,v) = rb (toUV n (t,v)) ∧ source.phiEps (t,v) = (1-eps)*φb (toUV n (t,v)) := by
    rw [← hrI hv, ← hφI hv]
    exact hData v hv
  have hAgreement := HE uIn huE V₀ hV₀ Ωb rb φb hSb hCb eps
    (hEps (min_le_of_right_le (min_le_of_left_le (min_le_right _ _))))
    hIn source
  obtain ⟨hΩMatch,hrMatch,hφMatch,hAnom,hChart⟩ :=
    hAgreement curve hSourceI hCurveD hCurveI hCurveC hSC hCurveIC hData' m hmpos
  obtain ⟨_,hrA,hφA,_,_⟩ :=
    hAgreement curveA hSourceI hCurveAD hCurveAI hCurveAC hSC (hCurveAI ▸ hCurveAIC) hData' m hmpos
  have hΩI' : EqOn dev.lapse curve.OmegaEpsSq I := hΩI.trans hΩMatch
  have hrI' : EqOn dev.radius curve.radiusEps I := hrI.trans hrMatch
  have hφI' : EqOn dev.scalar curve.phiEps I := hφI.trans hφMatch
  clear HB HT HA₀ HA HA' HE HP hAgreement
  refine ⟨η,XL,Ωm,rm,φm,hMix,dev,hMax,hCover,hSD,hID,hCI,hData,curve,hCurveI,hΩI',hrI',hφI',?_⟩
  intro q Q E F g J inv w r φ Ω L
  let J₀ := Icc z₀ (Q X)
  let E₀ := conePowerAnomaly source m
  let F₀ := renormalizedV E₀ (Q X)
  have hQ : StrictMonoOn Q (Iio 0) := negativePowerLabel_strictMono hmpos
  have hQC : Continuous Q := (continuous_abs.rpow_const (fun _ => Or.inr (by positivity))).neg
  have hz : Q uIn < Q t := hQ hu.2 ht hIn'
  obtain ⟨hEC,hFC,hFM⟩ := rr64b2Sides_coneChartOrder curve hX hmpos hz.le
  obtain ⟨hE₀C,hF₀C,hF₀M⟩ := rr64b2Sides_coneChartOrder source hX hmpos hz₀.le
  have hEmax (D : NonCollapsingSolutionData t X eps Λ) (V : ℝ) :
      conePowerAnomaly D m V =
        eps*(2-eps)*Real.log (2*partialV D.domain D.radius (t,outgoingPowerInverse m (max (Q t) V))) := by
    by_cases h : Q t < V
    · rw [max_eq_right h.le]
      exact ite_eq_left h
    · rw [max_eq_left (le_of_not_gt h)]
      exact ite_eq_right h
  have hEE : EqOn E₀ E (Iic (Q X)) := by
    intro y hy
    change conePowerAnomaly source m y = conePowerAnomaly curve m y
    rw [hEmax source,hEmax curve]
    exact hAnom hy
  have hFF : EqOn F₀ F (Iic (Q X)) := by
    intro y hy
    change renormalizedV E₀ (Q X) y = renormalizedV E (Q X) y
    unfold renormalizedV
    congr 1
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_ge (show y ≤ Q X from hy)] at hx
    exact congrArg Real.exp (hEE hx.2)
  let FP := fun p : ℝ × ℝ => (p.1,negativePowerChart k p.2)
  let T₀ := FP '' S
  let Z := fun p : ℝ × ℝ => (p.1,g p.2)
  let That := Z '' S
  let Z₀ := fun p : ℝ × ℝ => (p.1,F₀ p.2)
  let That₀ := Z₀ '' T₀
  have hNeg (p : ℝ × ℝ) (hp : p ∈ S) : p.2 < 0 := hp.2.trans_lt hX
  have hSourceGeom (p : ℝ × ℝ) (hp : p ∈ S) : p ∈ P₀ := by
    have hIncoming := hp.1.2.1.trans_lt ht
    have hv := vCurveEps_neg c Λ eps p.1 hΛ hd hIncoming
    have hSize := ((rr64A_sourceCurveCutoff hn hΛ).2 c hc uIn (hCut hUS) eps heCut' p.1
      ⟨hp.1.1,hp.1.2.1⟩).2
    rw [abs_of_neg hv,abs_of_neg hIncoming] at hSize
    exact ⟨hp.1.1,hp.1.2.1,(by linarith only [hSize,hIncoming] : p.1 ≤ vCurveEps c Λ eps p.1).trans
      hp.1.2.2.1,hp.2⟩
  have hMem (p : ℝ × ℝ) (hp : p ∈ S) : Q p.2 ∈ J :=
    ⟨hQ.monotoneOn hu.2 (hNeg p hp) ((hSourceGeom p hp).1.trans (hSourceGeom p hp).2.2.1),
      hQ.monotoneOn (hNeg p hp) hX hp.2⟩
  have hFP (p : ℝ × ℝ) (hp : p ∈ S) : (FP p).2 = Q p.2 := by
    change -(-p.2)^k = -|p.2|^(1/(2*m))
    rw [hqk,abs_of_neg (hNeg p hp)]
  have hMem₀ (p : ℝ × ℝ) (hp : p ∈ S) : Q p.2 ∈ J₀ := by
    rw [← hFP p hp]
    exact hMap₀ (mem_image_of_mem FP hp)
  have hQX : Q X < 0 := neg_lt_zero.mpr (Real.rpow_pos_of_pos (abs_pos.mpr hX.ne) _)
  have hFend : F (Q X) = Q X := rrF1ChDef_normalization _ _
  have hFX (p : ℝ × ℝ) (hp : p ∈ S) : g p.2 < 0 := by
    have hQXJ := (hMem p hp).1.trans (hMem p hp).2
    have hle := hFM.monotoneOn (hMem p hp) ⟨hQXJ,le_rfl⟩ (hMem p hp).2
    change g p.2 ≤ F (Q X) at hle
    rw [hFend] at hle
    exact hle.trans_lt hQX
  have hZ (p : ℝ × ℝ) (hp : p ∈ S) : Z₀ (FP p) = Z p :=
    Prod.ext rfl ((congrArg F₀ (hFP p hp)).trans (hFF (hMem p hp).2))
  have hThat : That₀ = That := by
    rw [show That₀ = (Z₀ ∘ FP) '' S from image_image _ _ _]
    exact image_congr hZ
  let w₀ := fun p : ℝ × ℝ => (p.1,negativePowerChart k⁻¹ (Function.invFunOn F₀ J₀ p.2))
  let r₀ := dev.radius ∘ w₀
  let φ₀ := dev.scalar ∘ w₀
  let Ω₀ := fun p : ℝ × ℝ =>
    dev.lapse (w₀ p)/(k*(-(w₀ p).2)^(k-1))*Real.exp (-E₀ (Function.invFunOn F₀ J₀ p.2))
  let L₀ := fun p => Real.log (Ω₀ p)
  have hW₀ (p : ℝ × ℝ) (hp : p ∈ S) : w₀ (Z p) = p := by
    have hInv₀ : Function.invFunOn F₀ J₀ (g p.2) = Q p.2 := by
      rw [← show F₀ (Q p.2) = g p.2 from hFF (hMem p hp).2]
      exact hF₀M.injOn.leftInvOn_invFunOn (hMem₀ p hp)
    refine Prod.ext ?_ ?_
    · rfl
    · change negativePowerChart k⁻¹ (Function.invFunOn F₀ J₀ (g p.2)) = p.2
      rw [hInv₀,← hFP p hp]
      exact negativePowerChart_inverse hk.ne' (hNeg p hp)
  have hW (p : ℝ × ℝ) (hp : p ∈ S) : w (Z p) = p := by
    have hInv : inv (Z p).2 = Q p.2 := hFM.injOn.leftInvOn_invFunOn (hMem p hp)
    refine Prod.ext ?_ ?_
    · rfl
    · change outgoingPowerInverse m (inv (Z p).2) = p.2
      rw [hInv]
      exact rrF1ChDef_powerInverse_left hmpos (hNeg p hp)
  have hR : EqOn r r₀ That := by
    rintro _ ⟨p,hp,rfl⟩
    change dev.radius (w (Z p)) = dev.radius (w₀ (Z p))
    rw [hW p hp,hW₀ p hp]
  have hΦ : EqOn φ φ₀ That := by
    rintro _ ⟨p,hp,rfl⟩
    change dev.scalar (w (Z p)) = dev.scalar (w₀ (Z p))
    rw [hW p hp,hW₀ p hp]
  have hΩ : EqOn Ω Ω₀ That := by
    rintro _ ⟨p,hp,rfl⟩
    have hInv₀ : Function.invFunOn F₀ J₀ (Z p).2 = Q p.2 := by
      change Function.invFunOn F₀ J₀ (g p.2) = Q p.2
      rw [← show F₀ (Q p.2) = g p.2 from hFF (hMem p hp).2]
      exact hF₀M.injOn.leftInvOn_invFunOn (hMem₀ p hp)
    have hInv : inv (Z p).2 = Q p.2 := hFM.injOn.leftInvOn_invFunOn (hMem p hp)
    dsimp only [Ω,Ω₀]
    rw [hW p hp,hW₀ p hp,hInv,hInv₀,hEE (hMem p hp).2,
      show q = k from hqk,Real.exp_neg,div_eq_mul_inv,mul_inv_rev]
    ring
  have hL : EqOn L L₀ That := fun _ hp => congrArg Real.log (hΩ hp)
  have hQDom : MapsTo Prod.snd S (Icc uIn X) := fun p hp =>
    ⟨(hSourceGeom p hp).1.trans (hSourceGeom p hp).2.2.1,hp.2⟩
  have hQMap : MapsTo Q (Icc uIn X) J := fun v hv =>
    ⟨hQ.monotoneOn hu.2 (hv.2.trans_lt hX) hv.1,hQ.monotoneOn (hv.2.trans_lt hX) hX hv.2⟩
  have hgCont : ContinuousOn g (Icc uIn X) := hFC.comp hQC.continuousOn hQMap
  have hgMono : StrictMonoOn g (Icc uIn X) :=
    hFM.comp (hQ.mono fun _ hv => hv.2.trans_lt hX) hQMap
  have hSeamJ : t ∈ Icc uIn X := ⟨hIn'.le,curve.hab.le⟩
  have hPhysInt := rr64b2Sides_physicalInterior hΛ he.1 hIn' ha₀ ha₁
  have hSizeAt (p : ℝ × ℝ) (hp : p ∈ S) : |p.1| ≤ UH := by
    have huNeg := hp.1.2.1.trans_lt ht
    rw [abs_of_neg huNeg]
    have hh := hu.1.trans hp.1.1
    linarith only [hh,hUH']
  intro p hp hseam side T dU dV z Uq Wq Bq
  rcases p with ⟨u,v⟩
  let V := Q v
  let Vhat := g v
  let b := inverseEpsilonCurve c Λ eps v
  have hv := hNeg (u,v) hp
  have hvHat := hFX (u,v) hp
  have hVJ := hMem (u,v) hp
  have hVJ₀ := hMem₀ (u,v) hp
  have hSmall (y : ℝ) (hy : y ∈ J₀) : |E₀ y| ≤ Real.log 2 := (hSmall₀ y hy).1
  obtain ⟨hVhat₁,hVhat₂⟩ := rrF1ChDef_comparability hQX.le hVJ₀ hE₀C hSmall
  change (1/2:ℝ)*|V| ≤ |F₀ V| at hVhat₁
  change |F₀ V| ≤ 2*|V| at hVhat₂
  rw [hFF hVJ.2] at hVhat₁ hVhat₂
  change (1/2:ℝ)*|V| ≤ |Vhat| at hVhat₁
  change |Vhat| ≤ 2*|V| at hVhat₂
  have hVhat₀ : |V| ≤ 2*|Vhat| := by linarith only [hVhat₁]
  obtain ⟨hb,hub,hbI,hu₁,hV,hV₁,hVhatSize,hYcurve,hWcurve,hCurve₁,hCurve₂,hCurve₃⟩ :=
    HW hc heTiny huW (u,v) hp Vhat hvHat hVhat₂
  have hbv : vCurveEps c Λ eps b = v := (rr64bW_inverseCurve hΛ hd hv).2
  let O := if v < t then Iio t else Ioi t
  have hO : O = Iio t ∨ O = Ioi t := by
    by_cases hh : v < t
    · exact Or.inl (ite_eq_left hh)
    · exact Or.inr (ite_eq_right hh)
  have hSide : side = S ∩ Prod.snd ⁻¹' Iio t ∨ side = S ∩ Prod.snd ⁻¹' Ioi t := by
    rcases hO with h | h
    · exact Or.inl (congrArg (fun A : Set ℝ => S ∩ Prod.snd ⁻¹' A) h)
    · exact Or.inr (congrArg (fun A : Set ℝ => S ∩ Prod.snd ⁻¹' A) h)
  obtain ⟨Oc,_,hOc,hT,_⟩ := rr64b2Sides_correctedOpenRestriction hQDom hSeamJ hgMono hSide
  obtain ⟨hTSol,hTCl⟩ := rr64b2Sides_prescribedSideSolution curve hX hmpos
    hStrip hNeg hPhysInt hz hMem O hO
  obtain ⟨_,hSeg,hRect⟩ := rr64b2Sides_correctedInitialRectangles hΛ hd he.1 hp hseam
    hQDom hgCont hgMono
  have hAllRows (p : ℝ × ℝ) (hp : p ∈ S) :
      let b := inverseEpsilonCurve c Λ eps p.2
      let x := Z p
      let X := |p.1|
      let W := |x.2|
      |r x-X/2| ≤ Cr*X^(a+2) ∧ |partialU That r x+1/2| ≤ Cu*X^2 ∧
      (Lo*(X^(a+2)+W^(2*m-1)) ≤ partialV That r x ∧
        partialV That r x ≤ Hi*(X^(a+2)+W^(2*m-1))) ∧
      (Lo*X^a ≤ Ω x ∧ Ω x ≤ Hi*X^a) ∧
      |partialU That φ x-d/X| ≤ C₁*X^(1-alphaC d) ∧
      |partialV That φ x| ≤ B'*(W^(m-1)*X^(-(1/2):ℝ)+X^(a+1)) ∧
      |partialU That (partialV That φ) x| ≤ B'*(W^(m-1)*X^(-(3/2):ℝ)+X^a) ∧
      |partialU That L x| ≤ C₁*X^(-1:ℝ) ∧
      |partialV That L x|+|partialV That L (b,g p.2)| ≤ B'*(X^(a+1)+W^(m-1)*|b|^(-(1/2):ℝ)) := by
    intro s x Xp Wp
    have hx : x ∈ That := mem_image_of_mem Z hp
    have hPow : FP p ∈ T₀ := mem_image_of_mem FP hp
    let Kc := (curveCoeffEps c Λ eps)^k
    have hKc : 0 < Kc := Real.rpow_pos_of_pos (rrP_curveCoefficient_pos hΛ) _
    have hβ := (Riid288.curveC_exponents ha₀ ha₁).2.1
    have hb₀ : s < 0 := (rr64bW_inverseCurve hΛ hd (hNeg p hp)).1
    have hbEq : vCurveEps c Λ eps s = p.2 := (rr64bW_inverseCurve hΛ hd (hNeg p hp)).2
    have hsEq : -(|(FP p).2|/Kc)^(1/(2-alphaC d)) = s := by
      apply strip2B_realFirstStripMatchingTime hKc hβ hb₀
      change -(Kc * |s|^(2-alphaC d)) = negativePowerChart k p.2
      rw [← hbEq]
      exact (firstStripPower_matchingCurve hΛ hd s).symm
    have hpS : p.1 ≤ s :=
      ((rr64bW_curveStrictMono hΛ hd).le_iff_le ((hSourceGeom p hp).2.1.trans ht.le) hb₀.le).1
        (hbEq.symm ▸ hp.1.2.2.1)
    have hsS : (s,p.2) ∈ S :=
      rr64bW_segmentInStrip hΛ hd ht rfl hp.1 hp.2 ⟨hpS,le_rfl⟩
    have hxc : (s,g p.2) ∈ That := mem_image_of_mem Z hsS
    obtain ⟨_,_,hR₁,hRU,_,hRV,hO,hφU,hφV,hφUV,hLU,_,hLV,_,_⟩ := hFirst₀ (FP p) hPow
    have hx₀ : Z₀ (FP p) = x := hZ p hp
    change |r₀ (Z₀ (FP p))-Xp/2| ≤ Cr*Xp^(a+2) at hR₁
    change |partialU That₀ r₀ (Z₀ (FP p))+1/2| ≤ Cu*Xp^2 at hRU
    change Lo*(Xp^(a+2)+|(Z₀ (FP p)).2|^(2*m-1)) ≤ partialV That₀ r₀ (Z₀ (FP p)) ∧
      partialV That₀ r₀ (Z₀ (FP p)) ≤ Hi*(Xp^(a+2)+|(Z₀ (FP p)).2|^(2*m-1)) at hRV
    change Lo*Xp^a ≤ Ω₀ (Z₀ (FP p)) ∧ Ω₀ (Z₀ (FP p)) ≤ Hi*Xp^a at hO
    change |partialU That₀ φ₀ (Z₀ (FP p))-d/Xp| ≤ C₁*Xp^(1-alphaC d) at hφU
    change |partialV That₀ φ₀ (Z₀ (FP p))| ≤ B'*(|(Z₀ (FP p)).2|^(m-1)*Xp^(-(1/2):ℝ)+Xp^(a+1)) at hφV
    change |partialU That₀ (partialV That₀ φ₀) (Z₀ (FP p))| ≤
      B'*(|(Z₀ (FP p)).2|^(m-1)*Xp^(-(3/2):ℝ)+Xp^a) at hφUV
    change |partialU That₀ L₀ (Z₀ (FP p))| ≤ C₁*Xp^(-1:ℝ) at hLU
    change |partialV That₀ L₀ (Z₀ (FP p))|+
      |partialV That₀ L₀ (-(|(FP p).2|/Kc)^(1/(2-alphaC d)),(Z₀ (FP p)).2)| ≤
      B'*(Xp^(a+1)+|(Z₀ (FP p)).2|^(m-1)*|-(|(FP p).2|/Kc)^(1/(2-alphaC d))|^(-(1/2):ℝ)) at hLV
    rw [hsEq] at hLV
    rw [hx₀] at hR₁ hRU hRV hO hφU hφV hφUV hLU hLV
    have huR := DoubleNull.partialU_congr hR hx
    have hvR := DoubleNull.partialV_congr hR hx
    have huP := DoubleNull.partialU_congr hΦ hx
    have hvP := DoubleNull.partialV_congr hΦ hx
    have huL := DoubleNull.partialU_congr hL hx
    have hvL := DoubleNull.partialV_congr hL hx
    have hvLc := DoubleNull.partialV_congr hL hxc
    have huvP : partialU That (partialV That φ) x = partialU That (partialV That φ₀) x :=
      DoubleNull.partialU_congr (fun _ hy => DoubleNull.partialV_congr hΦ hy) hx
    rw [hR hx,huR,hvR,hΩ hx,huP,hvP,huvP,huL,hvL,hvLc]
    rw [hThat] at hRU hRV hφU hφV hφUV hLU hLV
    exact ⟨hR₁,hRU,hRV,hO,hφU,hφV,hφUV,hLU,hLV⟩
  clear hFirst₀ hMap₀ hSmall₀ hUnique₀ hH₀ hEnd₀
  have hRSize (p : ℝ × ℝ) (hp : p ∈ S) :
      |p.1|/4 ≤ r (Z p) ∧ r (Z p) ≤ |p.1| ∧ |partialU That r (Z p)| ≤ 1 := by
    have hpNeg := hp.1.2.1.trans_lt ht
    have hrows := hAllRows p hp
    exact HH (abs_pos.mpr hpNeg.ne) (hSizeAt p hp) (sq_nonneg d) hrows.1 hrows.2.1
  have hPos : ∀ y ∈ T, 0 < r y := by
    rintro _ ⟨p,hp,rfl⟩
    have hpNeg := hp.1.1.2.1.trans_lt ht
    exact (div_pos (abs_pos.mpr hpNeg.ne) (by norm_num)).trans_le (hRSize p hp.1).1
  have enlarge {x s D : ℝ} (hdc : D ≤ B) (hs : 0 ≤ s) (hx : x ≤ D*s) : x ≤ B*s :=
    hx.trans (mul_le_mul_of_nonneg_right hdc hs)
  have hFirst (s : ℝ) (hs : s ∈ Icc u b) :
      let p := (s,Vhat)
      let X := |s|
      X/4 ≤ r p ∧ |r p| ≤ B*X ∧ |r p-X/2| ≤ B*X^(a+2) ∧
      |Ω p| ≤ B*X^a ∧ |partialU T r p| ≤ B ∧ |partialU T L p| ≤ B*X⁻¹ ∧
      |partialV T r p| ≤ B*(X^(a+2)+|Vhat|^(2*m-1)) ∧
      |partialU T φ p| ≤ B*X⁻¹ ∧ |partialU T φ p-d/X| ≤ B*X^(1-alphaC d) ∧
      |partialV T φ p| ≤ B*(|Vhat|^(m-1)*X^(-(1/2):ℝ)+X^(a+1)) ∧
      |partialU T (partialV T φ) p| ≤ B*(|Vhat|^(m-1)*X^(-(3/2):ℝ)+X^a) ∧
      |partialV T L p| ≤ B*(X^(a+1)+|Vhat|^(m-1)*|b|^(-(1/2):ℝ)) := by
    intro y Y
    have hsS : (s,v) ∈ S := rr64bW_segmentInStrip hΛ hd ht rfl hp.1 hp.2 hs
    have hs₀ : s < 0 := hs.2.trans_lt hb
    have hs₁ : |s| ≤ 1 := by
      rw [abs_of_neg hs₀]
      exact (neg_le_neg hs.1).trans (by simpa only [abs_of_neg (hub.trans_lt hb)] using hu₁)
    obtain ⟨hrErr,hru,hrv,hΩv,hpu,hpv,hpuv,hLu,hLv⟩ := hAllRows (s,v) hsS
    have hpO : y ∈ That ∩ Oc := hT ▸ hSeg s hs
    have hrLo := (hRSize (s,v) hsS).1
    have hrp : 0 ≤ partialV That r y := (by positivity : 0 ≤ Lo*(Y^(a+2)+|Vhat|^(2*m-1))).trans hrv.1
    have hΩp : 0 ≤ Ω y := (by positivity : 0 ≤ Lo*Y^a).trans hΩv.1
    have hSame : |Vhat| ≤ 2*|Vhat| :=
      le_mul_of_one_le_left (abs_nonneg _) (by norm_num)
    have hsFirst := Hfirst (T := That) (O := Oc) (Ω := Ω) (r := r) (φ := φ)
      (b := b) (d := d) (V := Vhat) (v := Vhat) hOc hm hmN hd₁ hb hSame hSame
      s hpO hs₀ hs₁ hrLo hrErr hru hrp hrv.2 hΩp hΩv.2 hpu hpv hpuv hLu hLv
    rw [← hT] at hsFirst
    have hLe : Bfirst ≤ B := by dsimp only [B]; linarith only [hBφLabel,hBΩLabel,hBsigned,hC]
    exact rr64b2Sides_increaseFirstOrderCoefficient (D := T) (Ω := Ω) (r := r) (φ := φ)
      (p := y) (W := Vhat) (T := b) hLe (abs_nonneg s) hsFirst
  let l := if t < v then t else b
  obtain ⟨hbl,hlv,hlV,hVtop,hQSide,hLSmooth,hPSmooth,D,hD,hTD,hbmap,hLEq,hREq,hPEq⟩ :=
    rr64b2Sides_matchingFibreInDevelopment (b := b) (v := v) hn hΛ hc (hCut hUS) heCut' hIn'
      curve dev.solution hCover hSourceGeom hmpos hX hbI hbv hseam hCurveI
      hΩI'.symm hrI'.symm hφI'.symm
  let Jb := Icc (Q l) V
  have hVb : V ∈ Jb := ⟨hlV.le,le_rfl⟩
  obtain ⟨hEb₂,hDer⟩ := HCH c hc uIn (hCut hUC) eps heCut curve hCurveD hCurveC
    (Q l) V hlV hVtop hQSide
  obtain ⟨_,hEs,hE₁,hE₂⟩ := hDer V hVb
  have hE₁' : |derivWithin E Jb V| ≤ K :=
    hE₁.trans ((mul_le_of_le_one_right hCH.le (he16.trans (by norm_num))).trans hCHK)
  have hE₂' : |iteratedDerivWithin 2 E Jb V| ≤ K/|V| :=
    hE₂.trans (div_le_div_of_nonneg_right
      ((mul_le_of_le_one_right hCH.le (he16.trans (by norm_num))).trans hCHK) (abs_nonneg _))
  have hCurveSol : IsDoubleNullSolution 3 Λ I curve.OmegaEpsSq curve.radiusEps curve.phiEps := by
    change curve.domainEps = I at hCurveI
    rw [← hCurveI]
    exact curve.solutionEps
  have hbIv : (b,v) ∈ I := ⟨hbI.1,hbI.2,hbl.trans hlv.le,hbv.symm ▸ le_rfl⟩
  have hpEnd : (b,Vhat) ∈ T := hSeg b ⟨hub,le_rfl⟩
  have hrEnd : r (b,Vhat) = dev.radius (b,v) := by
    have hpS : (b,v) ∈ S := rr64bW_segmentInStrip hΛ hd ht rfl hp.1 hp.2 ⟨hub,le_rfl⟩
    exact congrArg dev.radius (hW (b,v) hpS)
  have hrEndT : r (b,Vhat) = curve.radiusEps (b,v) :=
    hrEnd.trans (hrI' hbIv)
  have hrEndA : r (b,Vhat) = curveA.radiusEps (b,v) :=
    hrEnd.trans ((hrI.trans hrA) hbIv)
  have hEndS : (b,v) ∈ S := rr64bW_segmentInStrip hΛ hd ht rfl hp.1 hp.2 ⟨hub,le_rfl⟩
  obtain ⟨hrLo,hrHi,_⟩ := hRSize (b,v) hEndS
  have hrErr := (hAllRows (b,v) hEndS).1
  have hT2At := hT2 b hbI
  dsimp only at hT2At
  rw [hbv] at hT2At
  obtain ⟨_,hT2₁,hT2₂,_,hT2₃,_,hT2M⟩ := hT2At
  obtain ⟨hTR,hTP⟩ := hT2M 1 (by norm_num) (by norm_num)
  have hTP₂ := (hT2M 2 (by norm_num) (by norm_num)).2
  have hAAt := hAChart b hbI
  dsimp only at hAAt
  rw [hbv] at hAAt
  obtain ⟨_,_,hAR,hAM,_⟩ := hAAt
  have hAP₁ := (hAM 1 (by norm_num) (by norm_num)).1
  have hAP₂ := (hAM 2 (by norm_num) (by norm_num)).1
  let Jfull := Icc (Q b) V
  let PA := fun y => curveA.phiEps (b,outgoingPowerInverse m y)
  have hAP₁' : |iteratedDerivWithin 1 PA Jfull V| ≤ Cφ*|b|^(-(1/2):ℝ)*|V|^(m-1) := by
    change |iteratedDerivWithin 1 PA Jfull V| ≤ Cφ*|b|^(-1/2:ℝ)*(-V)^(m-((1:ℕ):ℝ)) at hAP₁
    simp only [neg_div,Nat.cast_one] at hAP₁
    rw [abs_of_neg hV]
    exact hAP₁
  have hAP₂' : |iteratedDerivWithin 2 PA Jfull V| ≤ Cφ*|b|^(-(1/2):ℝ)*|V|^(m-2) := by
    change |iteratedDerivWithin 2 PA Jfull V| ≤ Cφ*|b|^(-1/2:ℝ)*(-V)^(m-((2:ℕ):ℝ)) at hAP₂
    simp only [neg_div,Nat.cast_ofNat] at hAP₂
    rw [abs_of_neg hV]
    exact hAP₂
  have hAR' : Real.sqrt (curveA.radiusEps (b,v))*
      |iteratedDerivWithin 3 (fun y => PA y-chartPhi d m b y) Jfull V| ≤
      Cφ*|V|^(2*m-3)*|b|^(-1:ℝ)*|b|^(1/2:ℝ) := by
    rw [abs_of_neg hV]
    exact hAR.2.2.2
  have hb₁ : |b| ≤ 1 := by
    rw [abs_of_neg hb]
    exact (neg_le_neg hub).trans (by simpa only [abs_of_neg (hub.trans_lt hb)] using hu₁)
  have hFull (y : ℝ) (hy : y ∈ Icc b v) : (b,y) ∈ I :=
    ⟨hbI.1,hbI.2,hy.1,hbv.symm ▸ hy.2⟩
  have hCurve₁' : |V|^(m-1) ≤ K*|b| := hCurve₁.trans (mul_le_mul_of_nonneg_right hKWK (abs_nonneg _))
  have hCurve₂' : |b|^(2-alphaC d) ≤ K*|V| := hCurve₂.trans (mul_le_mul_of_nonneg_right hKWK (abs_nonneg _))
  have hCurve₃' : |b|^(a+1) ≤ K*|V| := hCurve₃.trans (mul_le_mul_of_nonneg_right hKWK (abs_nonneg _))
  have hWcurve' : |V|^m ≤ K*|b| := hWcurve.trans (mul_le_mul_of_nonneg_right hKWK (abs_nonneg _))
  have hYcurve' : |Vhat|^m ≤ K*|b| := hYcurve.trans (mul_le_mul_of_nonneg_right hKWK (abs_nonneg _))
  have hScalarEq : EqOn curve.phiEps curveA.phiEps I := hφMatch.symm.trans hφA
  obtain ⟨hRaw₁,hRaw₂,hRaw₃⟩ :=
    rr64b2Sides_transferMatchingScalar (c := d) hmpos hb hbl hlv hv hScalarEq hCurveSol.2.1
      hCurveSol.2.2.2.2.1 hFull hCφ.le hK.le hb₁ (hrEndA ▸ hrLo) hCurve₁'
      hAP₁' hAP₂' hAR'
  obtain ⟨hφ₂,hΩ₂,hφ₃,hΩ₃⟩ := rr64b2Sides_traceRowsOnSide (N := n) (C := C) (K := K) (A := Cr)
    (H := E) hD hTSol.2.1 hTD hlV hV hV₁ hb hm hmN hd₁ hidx hC.le hK.le hCr.le
    hCTC hCφC hRawC hEb₂ hLSmooth hPSmooth (fun y hy => (hDer y hy).1)
    hEs hE₁' hE₂' hpEnd hbmap hLEq hREq hPEq hWcurve' hCurve₃' hrLo hrHi hrErr hrEndT
    hT2₁ hT2₂ hT2₃ hTR hTP hTP₂ hRaw₁ hRaw₂ hRaw₃
  have hExp := rr64b2Sides_anomalyExpThree hEs
  have hBφB : Bφ*labelFactor ≤ B := by dsimp only [B]; linarith only [hBfirst,hBΩLabel,hBsigned,hC]
  have hBΩB : BΩ*labelFactor ≤ B := by dsimp only [B]; linarith only [hBfirst,hBφLabel,hBsigned,hC]
  have hBsB : Bsigned ≤ B := by dsimp only [B]; linarith only [hBfirst,hBφLabel,hBΩLabel,hC]
  have hCB : C ≤ B := by dsimp only [B]; linarith only [hBfirst,hBφLabel,hBΩLabel,hBsigned]
  obtain ⟨hφ₂',hΩ₂'⟩ := rr64b2Sides_lowerTraceLabel hN hm hmN (abs_nonneg b) hVhat₂ hVhat₀ hBφ.le hBΩ.le
    hBφB hBΩB hφ₂ hΩ₂
  have hSignedφ := enlarge hBsB (Real.rpow_nonneg (abs_nonneg V) (m-2)) hφ₃
  have hSignedΩ := enlarge hCB (mul_nonneg (Real.rpow_nonneg (abs_nonneg V) (m-2))
    (Real.rpow_nonneg (abs_nonneg b) (-(1/2):ℝ))) hΩ₃
  have haHalf : (1/2:ℝ) ≤ d^2 := (by norm_num : (1/2:ℝ) ≤ 3/4).trans ha₀
  have finish := HM (D := T) (Ω := Ω) (r := r) (φ := φ) (u := u) (b := b) (v := Vhat) (V := V)
    (c := d) (m := m) (α := alphaC d) (H := E V)
    hTSol hTCl hPos hub hb hu₁ hvHat hVhatSize hV hV₁ hVhat₂ hVhat₀
    hm hmN haHalf hidx hd₁ hα₀ hExp hYcurve' hWcurve'
    hCurve₁' hCurve₂' hSeg hRect hφ₂' hΩ₂' hSignedφ hSignedΩ hFirst
  exact finish

end CriticalCollapse.FrontierSIDES
