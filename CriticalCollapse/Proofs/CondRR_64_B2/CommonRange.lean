module

public import CriticalCollapse.Proofs.CondRR_64_B2.Main
public import CriticalCollapse.Proofs.CondRR_64_B2.SideEstimates
public import CriticalCollapse.Proofs.CondRR_64_B2.B1Regularity
public import CriticalCollapse.Proofs.CondRR_64_B2.FirstStripSideJets
public import CriticalCollapse.Proofs.CondRR_64_B2.Closure

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 NCData Elem EpsChainB GammaCe Ri211 Rrx294 RrChainA RrChainB
  RrChainC GarfEight FrontierSIDES

set_option autoImplicit false
/-- The C23 conclusion with the incoming and perturbation cutoffs supplied explicitly. -/
noncomputable abbrev rr64B2_conclusionOnRange (n : ℕ) (Λ U e C : ℝ) : Prop :=
    ∀ uIn ∈ Ico (-U) 0, ∀ V₀ > 0,
    ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog (b0c n))
        (paperLapse n Ωb) (fun p => rb (toUV n p)) (fun p => φb (toUV n p)) →
    ∀ eps ∈ Ioo (0 : ℝ) (min e (eps1 uIn)),
    let c := b0c n
    let t := uEps eps
    let G := regionIEps uIn t c Λ eps
    let B := firstStrip c Λ uIn eps
    ∀ Ω r φ : ℝ × ℝ → ℝ,
    IsDoubleNullSolution 2 Λ (G ∪ B) Ω r φ →
    HasCenterData G (phiCenterLog (cEps c eps)) Ω r φ →
    (∀ v, (t,v) ∈ G →
      r (t,v) = rb (toUV n (t,v)) ∧ φ (t,v) = (1-eps)*φb (toUV n (t,v))) →
    ∀ (source : NonCollapsingSolutionData t (epsilonSeam c Λ eps) eps Λ) (z : ℝ),
    z < firstStripPowerV c eps t →
    source.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn →
    source.domainEps = G → EqOn Ω source.OmegaEpsSq G →
    EqOn r source.radiusEps G → EqOn φ source.phiEps G →
    let d := cEps c eps
    let b := 1-d^2
    let m := 1/(2*b)
    let σ := firstStripPowerV c eps t
    let Vend := firstStripPowerV c eps (epsilonSeam c Λ eps)
    let J := Icc z Vend
    let H₀ := fun v => eps*(2-eps)*Real.log (2*partialV source.domain source.radius (t,v))
    let H := fun W => if σ < W then H₀ (outgoingPowerInverse m W)
      else H₀ (outgoingPowerInverse m σ)
    let χ := renormalizedV H Vend
    let P := fun p : ℝ × ℝ => (p.1,negativePowerChart b p.2)
    let F := fun p : ℝ × ℝ => (p.1,χ p.2)
    let T := P '' B
    let w := fun p : ℝ × ℝ => (p.1,negativePowerChart b⁻¹ p.2)
    let inv := Function.invFunOn χ J
    let wHat := fun p : ℝ × ℝ => (p.1,inv p.2)
    let R := r ∘ w
    let Φ := φ ∘ w
    let O := fun q => Ω (w q)/(b*(-(w q).2)^(b-1))
    let Lbar := fun q => Real.log (O q)
    let L := fun q => Lbar q-H q.2
    let rHat := R ∘ wHat
    let φHat := Φ ∘ wHat
    let ΩHat := fun q => O (wHat q)*Real.exp (-H (inv q.2))
    let LHat := fun q => Real.log (ΩHat q)
    let β := 2-alphaC d
    let K := (curveCoeffEps c Λ eps)^b
    let uC := fun W : ℝ => -(|W|/K)^(1/β)
    ContDiffOn ℝ 1 H J → MapsTo Prod.snd T J →
    let Bleft := B ∩ Prod.snd ⁻¹' Iio t
    let Bright := B ∩ Prod.snd ⁻¹' Ioi t
    let BleftClosed := closure Bleft
    let BrightClosed := closure Bright
    let Jleft := Icc z σ
    let Jright := Icc σ Vend
    let g := fun q : ℝ × ℝ => Real.exp (-H q.2)
    let j := fun q : ℝ × ℝ => derivWithin H J q.2
    let Q := fun f q => g q^2*(partialV T (partialV T f) q-j q*partialV T f q)
    let rVV := Q R
    let φVV := fun q => Real.sqrt (R q)*Q Φ q
    let φuVV := Q (partialU T Φ)
    let LuV := fun q => g q*partialV T (partialU T Lbar) q
    let ruuV := fun q => g q*partialV T (partialU T (partialU T R)) q
    let ruVV := Q (partialU T R)
    let LuVV := Q (partialU T Lbar)
    let W := fun q : ℝ × ℝ => |(F q).2|
    let X := fun q : ℝ × ℝ => |q.1|
    let Uc := fun q : ℝ × ℝ => |uC q.2|
    (∀ q ∈ T,
      let U := X q
      let V := W q
      let Y := Uc q
      |rVV q| ≤ C*(U^(2*d^2+3)+U^(d^2+2)*V^(m-1)*Y^(-(1/2):ℝ)+V^(2*m-2)) ∧
      |φVV q| ≤ C*(V^(m-2)+U^(2*d^2+5/2)) ∧
      |φuVV q| ≤ C*(U^(-(3/2):ℝ)*V^(m-2)+U^(2*d^2+1)) ∧
      |LuV q| ≤ C*(U^(d^2)+V^(m-1)*U^(-(3/2):ℝ)) ∧
      |ruuV q| ≤ C*U^(d^2) ∧
      |ruVV q| ≤ C*(U^(2*d^2+2)+U^(d^2+1)*V^(m-1)*Y^(-(1/2):ℝ)) ∧
      |LuVV q| ≤ C*(U^(2*d^2+1)+U^(-(3/2):ℝ)*V^(m-2))) ∧
    (∀ right : Bool,
      let S := if right then BrightClosed else BleftClosed
      let I := if right then Jright else Jleft
      let Tside := P '' S
      let D := F '' Tside
      ∀ q ∈ Tside,
        let p := F q
        let U := X q
        let V := W q
        let Y := Uc q
        let h₁ := derivWithin H I q.2
        let h₂ := iteratedDerivWithin 2 H I q.2
        let J := partialV Tside
        let Vhat := partialV D
        |Vhat (Vhat LHat) p| ≤ C*(U^(2*d^2+2)+V^(m-2)*Y^(-(1/2):ℝ)) ∧
        |Vhat (Vhat (Vhat rHat)) p| ≤
          C*(U^(3*d^2+4)+U^(d^2+2)*V^(m-2)*Y^(-(1/2):ℝ)+V^(2*m-3)) ∧
        |Real.sqrt (rHat p)*Vhat (Vhat (Vhat φHat)) p| ≤
          C*(U^(3*d^2+7/2)+V^(m-3)+V^(m-2)*Y^(-(1/2):ℝ)*U^(d^2+3/2)) ∧
        Vhat (Vhat LHat) p = (g q)^2*(J (J L) q-h₁*J L q) ∧
        (∀ f fHat : ℝ × ℝ → ℝ, (f = R ∧ fHat = rHat) ∨ (f = Φ ∧ fHat = φHat) →
          Vhat (Vhat (Vhat fHat)) p =
            (g q)^3*(J (J (J f)) q-3*h₁*J (J f) q+(2*h₁^2-h₂)*J f q))) ∧
    (∀ right : Bool,
      let S := if right then Bright else Bleft
      let I := if right then Jright else Jleft
      let Tside := P '' S
      let D := F '' Tside
      ∀ q ∈ Tside,
        let p := F q
        let U := X q
        let V := W q
        let Y := Uc q
        let h₁ := derivWithin H I q.2
        let h₂ := iteratedDerivWithin 2 H I q.2
        let h₃ := iteratedDerivWithin 3 H I q.2
        let J := partialV Tside
        let Vhat := partialV D
        partialV D (partialV D (rHat)) p = rVV q ∧
        (Real.sqrt (rHat p) * partialV D (partialV D (φHat)) p) = φVV q ∧
        partialU D (partialV D (partialV D (φHat))) p = φuVV q ∧
        partialU D (partialV D (LHat)) p = LuV q ∧
        partialU D (partialU D (partialV D (rHat))) p = ruuV q ∧
        partialU D (partialV D (partialV D (rHat))) p = ruVV q ∧
        partialU D (partialV D (partialV D (LHat))) p = LuVV q ∧
        |Vhat (Vhat (Vhat LHat)) p| ≤
          C*(U^(3*d^2+3)+V^(m-2)*Y^(-(1/2):ℝ)+V^(m-3)*U^(-(1/2):ℝ)) ∧
        |Vhat (Vhat (Vhat (Vhat rHat))) p| ≤
          C*(U^(4*d^2+5)+U^(d^2+2)*V^(m-2)*Y^(-(1/2):ℝ)+V^(m-3)) ∧
        Vhat (Vhat (Vhat LHat)) p =
          (g q)^3*(J (J (J L)) q-3*h₁*J (J L) q+(2*h₁^2-h₂)*J L q) ∧
        Vhat (Vhat (Vhat (Vhat rHat))) p =
          (g q)^4*(J (J (J (J R))) q-6*h₁*J (J (J R)) q+
            (11*h₁^2-4*h₂)*J (J R) q+(-6*h₁^3+7*h₁*h₂-h₃)*J R q)) ∧
    (∀ q ∈ T,
      let s := uC q.2
      let A := Iio (0 : ℝ)
      let M := fun V : ℝ => Real.log (1+|V|^m*|s|^(-(1/2):ℝ))
      Real.exp (-3*H q.2)*(4*d^2*iteratedDerivWithin 3 M A q.2) +
        Real.exp (-3*H q.2)*(2*d*iteratedDerivWithin 3 (chartPhi d m s) A q.2) = 0)

/-- Assemble C23 on the intersection of B1 and the range of a SIDES estimate. -/
theorem rr64B2_assembleOnCommonRange (hSEAM : Skel.RR_64_B2_SEAM)
    {n : ℕ} {Λ US eS C : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0)
    (hSides : rr64B2_suppliedSideRowsOnRange n Λ US eS C) :
    let hB1 := rr64B1_constructedSourceContract hn hΛ 0 le_rfl
    rr64B2_conclusionOnRange n Λ (min hB1.choose US) (min hB1.choose_spec.2.choose eS) C := by
  let hB1 := rr64B1_constructedSourceContract hn hΛ 0 le_rfl
  let U := hB1.choose
  let e := hB1.choose_spec.2.choose
  change rr64B2_conclusionOnRange n Λ (min U US) (min e eS) C
  intro uIn hu V₀ hV₀ Ωb rb φb hBg hBgC eps he c t G B Ω r φ
    hSol hCen hTrace source z hz hDom hG hΩ hr hφ d b m σ Vend J H₀ H χ P F T w inv
    wHat R Φ O Lbar L rHat φHat ΩHat LHat β K uC hH hMap Bleft Bright BleftClosed
    BrightClosed Jleft Jright g j Q rVV φVV φuVV LuV ruuV ruVV LuVV W X Uc
  have incoming {U' : ℝ} (hU' : min U US ≤ U') : uIn ∈ Ico (-U') 0 :=
    ⟨(neg_le_neg hU').trans hu.1,hu.2⟩
  have perturbation {e' : ℝ} (he' : min e eS ≤ e') : eps ∈ Ioo 0 (min e' (eps1 uIn)) :=
    ⟨he.1,he.2.trans_le (min_le_min he' le_rfl)⟩
  have huB := incoming (min_le_left U US)
  have heB := perturbation (min_le_left e eS)
  have hCap : eps ≤ 1/16 :=
    (heB.2.trans_le (min_le_left _ _)).le.trans hB1.choose_spec.2.choose_spec.2.1
  have hBuild := hB1.choose_spec.2.choose_spec.2.2
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hBuild⟩ := hBuild
  obtain ⟨_,_,_,_,_,hMix,_⟩ := hBuild uIn huB V₀ hV₀ Ωb rb φb hBg hBgC eps heB
  have hIn : uIn < t := hMix.u_lt
  have hc := b0c_sq_eq n hn
  obtain ⟨hc₀,hc₁⟩ := rrP_sourceParameterBounds hn hc
  have hShift := rrP_parameterShifts hc₀ hc₁ he.1.le hCap
  have ha₀ : 3/4 ≤ d^2 := hShift.2.2.2.1.le
  have ha₁ : d^2 < 1 := hShift.2.2.2.2.1.trans_lt hc₁
  have hd : d ≠ 0 := sq_pos_iff.mp ((by norm_num : (0:ℝ) < 3/4).trans_le ha₀)
  have hPhysical := rr64B2_regularity_on_B1_range hn hΛ 0 le_rfl uIn huB V₀ hV₀ Ωb rb φb
    hBg hBgC eps heB Ω r φ hSol hCen hTrace source hG hΩ hr hφ
  have hPower : IsDoubleNullSolution 3 Λ T O R Φ :=
    rr64B2_powerSolution_of_physicalUnion hΛ he.1 hIn ha₀ ha₁ hPhysical
  have hJets := rr64B2_firstStripSideJets hΛ he.1 hIn ha₀ ha₁ source Ω r φ hz hH hMap hPower
  obtain ⟨hEnd,_,_⟩ := rr64B2_sideAnomalyRegularity (c := c) (z := z) ha₁
    (vCurveEps_neg c Λ eps t hΛ hd (uEps_neg he.1)) source
  have hWeight := rr64B2_firstStripWeightContinuous (c := c) (H := H) hΛ he.1 hd
    (hz.trans hEnd) hH hMap
  have mono (i k l : ℝ) : ContinuousOn (fun q => (X q)^i * (W q)^k * (Uc q)^l) T :=
    hWeight i k l
  have hw₁ (i : ℝ) : ContinuousOn (fun q => (X q)^i) T := by
    simpa only [Real.rpow_zero, mul_one] using mono i 0 0
  have hw₂ (k : ℝ) : ContinuousOn (fun q => (W q)^k) T := by
    simpa only [Real.rpow_zero, one_mul, mul_one] using mono 0 k 0
  have hw₃ (k l : ℝ) : ContinuousOn (fun q => (W q)^k * (Uc q)^l) T := by
    simpa only [Real.rpow_zero, one_mul] using mono 0 k l
  have hw₄ (i k : ℝ) : ContinuousOn (fun q => (X q)^i * (W q)^k) T := by
    simpa only [Real.rpow_zero, mul_one] using mono i k 0
  obtain ⟨c₁,c₂,c₃,c₄,c₅,c₆,c₇,hRead,hCancel⟩ :=
    RR_64_B2_readings_of_skel hSEAM n Λ hn hΛ uIn huB V₀ hV₀ Ωb rb φb
      hBg hBgC eps heB Ω r φ hSol hCen hTrace source z hz hDom hG hΩ hr hφ hH hMap
  have hOpen := hSides uIn (incoming (min_le_right U US)) V₀ hV₀ Ωb rb φb hBg hBgC eps
    (perturbation (min_le_right e eS)) hIn.le hCap Ω r φ hSol hCen hTrace source z hz hG
    hΩ hr hφ hMap
  have close {f weight : ℝ × ℝ → ℝ} (hf : ContinuousOn f T) (hw : ContinuousOn weight T)
      (h : ∀ right : Bool, ∀ q ∈ P '' (B ∩ Prod.snd ⁻¹' (if right then Ioi t else Iio t)),
        |f q| ≤ C*weight q) : ∀ q ∈ T, |f q| ≤ C*weight q :=
    rr64B2_closeFirstStripReading hΛ he.1 hIn ha₀ ha₁ hf hw h
  have sideSet (side : Bool) :
      B ∩ Prod.snd ⁻¹' (if side then Ioi t else Iio t) = (if side then Bright else Bleft) := by
    cases side <;> rfl
  have read (side : Bool) (q : ℝ × ℝ)
      (hq : q ∈ P '' (B ∩ Prod.snd ⁻¹' (if side then Ioi t else Iio t))) :=
    by
      have readings := hRead side q (sideSet side ▸ hq)
      dsimp only at readings
      rw [← sideSet side] at readings
      exact readings
  have substitute {x y weight : ℝ} (hxy : x = y) (hx : |x| ≤ C*weight) : |y| ≤ C*weight :=
    hxy ▸ hx
  have hb₁ := close c₁ (((hw₁ (2*d^2+3)).add (mono (d^2+2) (m-1) (-(1/2):ℝ))).add (hw₂ (2*m-2)))
    (fun side q hq => by
      exact substitute (read side q hq).1 (hOpen side q hq).1)
  have hb₂ := close c₂ ((hw₂ (m-2)).add (hw₁ (2*d^2+5/2)))
    (fun side q hq => by
      exact substitute (read side q hq).2.1 (hOpen side q hq).2.1)
  have hb₃ := close c₃ ((hw₄ (-(3/2):ℝ) (m-2)).add (hw₁ (2*d^2+1)))
    (fun side q hq => by
      exact substitute (read side q hq).2.2.1 (hOpen side q hq).2.2.1)
  have hb₄ := close c₄ ((hw₁ (d^2)).add ((hw₂ (m-1)).mul (hw₁ (-(3/2):ℝ))))
    (fun side q hq => by
      exact substitute (read side q hq).2.2.2.1 (hOpen side q hq).2.2.2.1)
  have hb₅ := close c₅ (hw₁ (d^2))
    (fun side q hq => by
      exact substitute (read side q hq).2.2.2.2.1 (hOpen side q hq).2.2.2.2.1)
  have hb₆ := close c₆ ((hw₁ (2*d^2+2)).add (mono (d^2+1) (m-1) (-(1/2):ℝ)))
    (fun side q hq => by
      exact substitute (read side q hq).2.2.2.2.2.1 (hOpen side q hq).2.2.2.2.2.1)
  have hb₇ := close c₇ ((hw₁ (2*d^2+1)).add (hw₄ (-(3/2):ℝ) (m-2)))
    (fun side q hq => by
      exact substitute (read side q hq).2.2.2.2.2.2 (hOpen side q hq).2.2.2.2.2.2.1)
  refine ⟨fun q hq => ⟨hb₁ q hq,hb₂ q hq,hb₃ q hq,hb₄ q hq,hb₅ q hq,hb₆ q hq,hb₇ q hq⟩,
    ?_,?_,hCancel⟩
  · intro side S I Tside D q hq p u v y h₁ h₂ V Vhat
    have hSide : S = closure (B ∩ Prod.snd ⁻¹' (if side then Ioi t else Iio t)) := by
      cases side <;> rfl
    change q ∈ P '' S at hq
    rw [hSide] at hq
    dsimp only [D,Tside,V,Vhat]
    rw [hSide]
    obtain ⟨_,_,hOC,hCT,hDense,_⟩ := rr64B2_sideDomains hΛ he.1 hIn ha₀ ha₁ hMap side
    obtain ⟨hLc,hRc,hφc,hDc,hJc⟩ := hJets side true
    have hDo := (hJets side false).2.2.2.1
    have hχ : ContinuousOn χ (Prod.snd '' (P '' closure (B ∩ Prod.snd ⁻¹'
        (if side then Ioi t else Iio t)))) :=
      (rrF1ChDef_diffeomorphism (hz.trans hEnd) 1 hH).contDiffOn.continuousOn.mono
        (by rintro _ ⟨p,hp,rfl⟩; exact hMap (hCT hp))
    have wL := ((hw₁ (2*d^2+2)).add (hw₃ (m-2) (-(1/2):ℝ))).mono hCT
    have wR := (((hw₁ (3*d^2+4)).add (mono (d^2+2) (m-2) (-(1/2):ℝ))).add
      (hw₂ (2*m-3))).mono hCT
    have hCross := (hw₃ (m-2) (-(1/2):ℝ)).mul (hw₁ (d^2+3/2))
    have wφ := (((hw₁ (3*d^2+7/2)).add (hw₂ (m-3))).add hCross).mono hCT
    obtain ⟨bL,bR,bφ⟩ := rr64B2_closeSideBounds hOC hDense hχ hDc hDo hLc
      (hRc.of_le (by norm_num)) hφc wL wR wφ
      (fun q hq => ⟨(hOpen side q hq).2.2.2.2.2.2.2.1,
        (hOpen side q hq).2.2.2.2.2.2.2.2.1,(hOpen side q hq).2.2.2.2.2.2.2.2.2.1⟩) q hq
    obtain ⟨jL,jR,jφ,_,_⟩ := hJc q hq
    refine ⟨?_,?_,?_,jL,?_⟩
    · exact bL
    · exact bR
    · exact bφ
    rintro f fHat (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact jR
    · exact jφ
  · intro side S I Tside D q hq p u v y h₁ h₂ h₃ V Vhat
    change q ∈ P '' S at hq
    rw [← show _ = S from sideSet side] at hq
    dsimp only [D,Tside,V,Vhat]
    rw [← show _ = S from sideSet side]
    have ⟨r₁,r₂,r₃,r₄,r₅,r₆,r₇⟩ := read side q hq
    have bounds := (hOpen side q hq).2.2.2.2.2.2.2.2.2.2
    have jets := (hJets side false).2.2.2.2 q hq
    exact ⟨r₁,r₂,r₃,r₄,r₅,r₆,r₇,bounds.1,bounds.2,jets.2.2.2.1,jets.2.2.2.2⟩

/-- The C23 conclusion on the intersection of the landed SIDES range and B1. -/
theorem rr64B2_on_common_range (hSEAM : Skel.RR_64_B2_SEAM) :
  ∀ (n : ℕ) (Λ : ℝ) (hn : 4 ≤ n) (hΛ : Λ < 0),
    ∃ C > 0, ∃ US > 0, ∃ eS > 0,
    let hB1 := rr64B1_constructedSourceContract hn hΛ 0 le_rfl
    rr64B2_conclusionOnRange n Λ (min hB1.choose US) (min hB1.choose_spec.2.choose eS) C := by
  intro n Λ hn hΛ
  obtain ⟨C,hC,US,hUS,eS,heS,hSides⟩ := rr64B2_openSideBounds_on_SIDES_range hn hΛ
  exact ⟨C,hC,US,hUS,eS,heS,rr64B2_assembleOnCommonRange hSEAM hn hΛ hSides⟩

/-- Full B1-range side estimates give the C23 conclusion on that range. -/
theorem rr64B2_of_sides_on_B1_range (hSEAM : Skel.RR_64_B2_SEAM)
    (hSIDES : rr64b2SidesOnB1Range) :
    ∀ (n : ℕ) (Λ : ℝ) (hn : 4 ≤ n) (hΛ : Λ < 0),
      ∃ C > 0,
        let hB1 := rr64B1_constructedSourceContract hn hΛ 0 le_rfl
        rr64B2_conclusionOnRange n Λ hB1.choose hB1.choose_spec.2.choose C := by
  intro n Λ hn hΛ
  let hB1 := rr64B1_constructedSourceContract hn hΛ 0 le_rfl
  let U := hB1.choose
  let e := hB1.choose_spec.2.choose
  obtain ⟨C,hC,hSides⟩ := hSIDES hn hΛ
  have hN : (4 : ℝ) ≤ n := by exact_mod_cast hn
  let η := (6*(n:ℝ)-1)/(160*(n:ℝ)^2)
  have hη : 0 < η := div_pos (by linarith) (by positivity)
  have hFull : rr64b2SidesOnRange n Λ U e C := hSides η ⟨hη,le_rfl⟩
  refine ⟨C,hC,?_⟩
  change rr64B2_conclusionOnRange n Λ U e C
  have hBounds : rr64B2_conclusionOnRange n Λ (min U U) (min e e) C :=
    rr64B2_assembleOnCommonRange hSEAM hn hΛ (rr64B2_transferSideRows hn hΛ hFull)
  simpa only [min_self] using hBounds

/-- Graph node RR-64-B2 (Theorem C23 and RR64B-CLOSE §2.5):
assemble the C23 estimates on the common range with one coefficient
for all admissible `eta` as required by. -/
theorem RR_64_B2_of_skel (h_RR_64_B2_SEAM : Skel.RR_64_B2_SEAM)
    (h_RR_64_B2_SIDES : type_of% @FrontierSIDES.rr64b2Sides_source) : Skel.RR_64_B2 := by
  intro n Λ hn hΛ
  let hB1 := rr64B1_constructedSourceContract hn hΛ 0 le_rfl
  let hSides := h_RR_64_B2_SIDES hn hΛ
  let C := hSides.choose
  refine ⟨C,hSides.choose_spec.1,?_⟩
  intro eta heta
  let hSidesEta := hSides.choose_spec.2 eta heta
  let US := hSidesEta.choose
  let eS := hSidesEta.choose_spec.2.choose
  have hRows : rr64b2SidesOnRange n Λ US eS C := hSidesEta.choose_spec.2.choose_spec.2
  have hCappedRows : rr64b2SidesOnRange n Λ US (min eS (1/3184:ℝ)) C := by
    intro uIn hu V₀ hV₀ Ωb rb φb hBg hBgC eps he hTime
    exact hRows uIn hu V₀ hV₀ Ωb rb φb hBg hBgC eps
      ⟨he.1, he.2.trans_le (min_le_min_right _ (min_le_left _ _))⟩ hTime
  change rr64B2_conclusionOnRange n Λ (min hB1.choose US)
    (min (min hB1.choose_spec.2.choose eS) (1/3184:ℝ)) C
  have hBounds := rr64B2_assembleOnCommonRange h_RR_64_B2_SEAM hn hΛ
    (rr64B2_transferSideRows hn hΛ hCappedRows)
  simpa only [min_assoc] using hBounds

end CriticalCollapse.Cond
