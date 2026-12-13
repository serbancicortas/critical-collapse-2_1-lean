module

public import CriticalCollapse.Proofs.RrChainB.FirstStripPrescribedPointwise
public import CriticalCollapse.Proofs.RrChainB.FirstStripStandingPowerLapse
public import CriticalCollapse.Proofs.RrChainB.FirstStripCleanLapseTransport
public import CriticalCollapse.Proofs.RrChainB.FirstStripCorrectedEnergies
public import CriticalCollapse.Proofs.RrChainB.FirstStripCorrectedPointwise
public import CriticalCollapse.Proofs.EpsChainB.FirstStripMixedScalar

@[expose] public section

namespace CriticalCollapse.RrChainB

open Set MeasureTheory Geom NCData Elem EpsChainB Gcc258 LocRi191 B0 B0x287 RrChainC
  RrChainD DoubleNull GammaCe Prio12 Rrx294 Ri211

/-- Graph node RR-64-B1 (RR-64-B §§1–3, RR64B-CLOSE §§3–4).
The prescribed development covers the closed first strip, with the
energy, metric and pointwise estimates in both first-strip charts. -/
theorem rr64B1_constructedSourceContract {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 ≤ A) :
    ∃ U > 0, ∃ e > 0, e ≤ 1/16 ∧ ∃ Cγ > 0, ∃ Cd > 0, ∃ Cr > 0, ∃ Cu > 0,
    ∃ lo > 0, ∃ hi > 0, ∃ C > 0, ∃ B > 0, ∃ J₀ > 0,
    ∀ uIn ∈ Ico (-U) 0, ∀ V0 > 0,
    ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog (b0c n))
        (paperLapse n Ωb) (fun p => rb (toUV n p)) (fun p => φb (toUV n p)) →
    ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
      let c := b0c n
      let t := uEps eps
      let d := cEps c eps
      let a := d^2
      let b := 1-a
      let m := 1/(2*b)
      let β := 2-alphaC d
      let K := (curveCoeffEps c Λ eps)^b
      let S := firstStrip c Λ uIn eps
      let I := regionIEps uIn t c Λ eps
      let X := vCurveEps c Λ eps t
      let P₀ := kM uIn t X
      let a₀ := phiCenterLog d
      ∃ (η : ℝ) (XL : ℝ → ℝ × ℝ × ℝ) (Ωm rm φm : ℝ × ℝ → ℝ),
        MixedData 3 Λ uIn t X η a₀ XL Ωm rm φm ∧
        ∃ dev : BackwardDevelopment 3 Λ P₀ (dataM uIn t X)
          centerLine a₀ (fun p => Real.exp (mixedDatum t a₀ XL p).2.1)
          (fun p => (mixedDatum t a₀ XL p).1) (fun p => (mixedDatum t a₀ XL p).2.2),
          IsMaximalBackwardDevelopment dev ∧
        let D := dev.domain
        let Ω := dev.lapse
        let r := dev.radius
        let φ := dev.scalar
        let F := fun q : ℝ × ℝ => (q.1,negativePowerChart b q.2)
        let T := F '' S
        let VC := fun x : ℝ => -(K*|x|^β)
        let uC := fun W : ℝ => -(|W|/K)^(1/β)
        let Q := fun p : ℝ × ℝ =>
          {q : ℝ × ℝ | q.1 ∈ Icc p.1 (uC p.2) ∧ VC q.1 ≤ q.2 ∧ q.2 ≤ p.2}
        let w := fun q : ℝ × ℝ => (q.1,negativePowerChart b⁻¹ q.2)
        let θ := fun v => Real.sqrt (r (uCurve d Λ v,v)) *
          partialV D φ (uCurve d Λ v,v) / partialV D r (uCurve d Λ v,v)
        let φC := fun u => φ (u,vCurve d Λ u)
        let Φ := phiA d Λ θ φC ∘ w
        let ψ := fun q => φ (w q)-Φ q
        let f := partialU T ψ
        let g := partialV T ψ
        let R := r ∘ w
        let L := fun q => Ω (w q)/(b*(-(w q).2)^(b-1))
        let γ := Model2.renormLapse D Ω r
        UniqueDiffOn ℝ I ∧ I ⊆ D ∧
        HasCenterData I a₀ Ω r φ ∧
        (∀ v, (t,v) ∈ I → r (t,v) = rb (toUV n (t,v)) ∧
          φ (t,v) = (1-eps)*φb (toUV n (t,v))) ∧
        P₀ ⊆ D ∧ S ⊆ D ∧ IsDoubleNullSolution 3 Λ S Ω r φ ∧
        IsDoubleNullSolution 3 Λ T (fun p => Ω (w p)/(b*(-(w p).2)^(b-1)))
          (r ∘ w) (φ ∘ w) ∧
        (∀ p ∈ S,
          ((∫ W in VC p.1..(F p).2, (g (p.1,W))^2) +
            (∫ z in Q (F p), |z.1|⁻¹*(g z)^2 ∂(volume.prod volume)) ≤
            (1/2)*|p.1|^(RiiEps.energyOne m)) ∧
          ((∫ x in p.1..uC (F p).2, |x|^a*(f (x,(F p).2))^2) ≤
            (1/2)*|p.1|^(RiiEps.energyTwo m)) ∧
          |γ p/gammaA d Λ p-1| ≤ Cγ*|p.1|^β ∧
          (∃ e, |e| ≤ Cd*|p.1|^β ∧ partialV D r p = dvRA d Λ p*(1+e)) ∧
          |r p-|p.1|/2| ≤ Cr*|p.1|^(a+2) ∧ |partialU D r p+1/2| ≤ Cu*|p.1|^2) ∧
        (∀ p ∈ S,
          R (F p) = r p ∧ partialU T R (F p) = partialU D r p) ∧
        (∀ q ∈ T,
          let X := |q.1|
          let W := (|q.2|^(2*m-1)*X^(-a)+X^(2:ℝ))⁻¹
          let Y := X^(a+2)+|q.2|^(2*m-1)
          (lo*W ≤ L q/partialV T R q ∧ L q/partialV T R q ≤ hi*W) ∧
          (lo*Y ≤ partialV T R q ∧ partialV T R q ≤ hi*Y) ∧
          lo*X^a ≤ L q ∧ L q ≤ hi*X^a) ∧
        (∀ q ∈ T,
          abs (partialU T (φ ∘ w) q-d/|q.1|) ≤ C*|q.1|^(1-a*(a+1)) ∧
          |partialV T (φ ∘ w) q| ≤ C*(|q.2|^(m-1)*|q.1|^(-(1/2):ℝ)+|q.1|^(a+1)) ∧
          |partialU T (partialV T (φ ∘ w)) q| ≤ C*(|q.2|^(m-1)*|q.1|^(-(3/2):ℝ)+|q.1|^a) ∧
          |partialU T (fun z => Real.log (L z)) q| ≤ C*|q.1|^(-1:ℝ) ∧
          |partialU T (partialU T R) q| ≤ C*|q.1|) ∧
        ∃ source : NonCollapsingSolutionData t (epsilonSeam c Λ eps) eps Λ,
        ∃ z < firstStripPowerV c eps t,
          let Vend := firstStripPowerV c eps (epsilonSeam c Λ eps)
          let J := Icc z Vend
          let H₀ := fun v => eps*(2-eps)*Real.log (2*partialV source.domain source.radius (t,v))
          let H := fun W => if firstStripPowerV c eps t < W then H₀ (outgoingPowerInverse m W)
            else H₀ (outgoingPowerInverse m (firstStripPowerV c eps t))
          let χ := renormalizedV H Vend
          let Fhat := fun q : ℝ × ℝ => (q.1,χ q.2)
          let That := Fhat '' T
          let inv := Function.invFunOn χ J
          let wHat := fun q : ℝ × ℝ => (q.1,inv q.2)
          let rHat := R ∘ wHat
          let φHat := (φ ∘ w) ∘ wHat
          let LHat := fun q => L (wHat q)*Real.exp (-H (inv q.2))
          let ψHat := ψ ∘ wHat
          let fHat := partialU That ψHat
          let gHat := partialV That ψHat
          let clean := fun q : ℝ × ℝ => partialV T (fun y => Real.log (L y)) q - derivWithin H J q.2
          source.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn ∧
          source.domainEps = I ∧ EqOn Ω source.OmegaEpsSq I ∧ EqOn r source.radiusEps I ∧
          EqOn φ source.phiEps I ∧
          ContDiffOn ℝ 1 H J ∧ MapsTo Prod.snd T J ∧ UniqueDiffOn ℝ That ∧ χ Vend = Vend ∧
          (∀ W ∈ J, |H W| ≤ Real.log 2 ∧ |derivWithin H J W| ≤ J₀*eps) ∧
          ∀ q ∈ T,
            let qc := (uC q.2,q.2)
            let qHat := Fhat q
            let qcHat := Fhat qc
            let VHat := |qHat.2|
            let Uq := |q.1|
            let Uc := |qc.1|
            let QHat := {y : ℝ × ℝ | y.1 ∈ Icc q.1 qc.1 ∧ y.2 ∈ Icc (χ (VC y.1)) qHat.2}
            let W := (VHat^(2*m-1)*Uq^(-a)+Uq^(2:ℝ))⁻¹
            let Y := Uq^(a+2)+VHat^(2*m-1)
            let lo' := lo/(2*(2:ℝ)^(2*(n:ℝ)))
            let hi' := 2*(2:ℝ)^(2*(n:ℝ))*hi
            let B' := 2*B*(2:ℝ)^(n:ℝ)
            ((∫ V in χ (VC q.1)..qHat.2, (gHat (q.1,V))^2) +
              (∫ y in QHat, |y.1|⁻¹*(gHat y)^2 ∂(volume.prod volume))) ≤ Uq^(RiiEps.energyOne m) ∧
            (∫ x in q.1..qc.1, |x|^a*(fHat (x,qHat.2))^2) ≤ Uq^(RiiEps.energyTwo m) ∧
            |rHat qHat-Uq/2| ≤ Cr*Uq^(a+2) ∧
            |partialU That rHat qHat+1/2| ≤ Cu*Uq^2 ∧
            (lo'*W ≤ LHat qHat/partialV That rHat qHat ∧ LHat qHat/partialV That rHat qHat ≤ hi'*W) ∧
            (lo'*Y ≤ partialV That rHat qHat ∧ partialV That rHat qHat ≤ hi'*Y) ∧
            (lo'*Uq^a ≤ LHat qHat ∧ LHat qHat ≤ hi'*Uq^a) ∧
            abs (partialU That φHat qHat-d/Uq) ≤ C*Uq^(1-a*(a+1)) ∧
            |partialV That φHat qHat| ≤ B'*(VHat^(m-1)*Uq^(-(1/2):ℝ)+Uq^(a+1)) ∧
            |partialU That (partialV That φHat) qHat| ≤ B'*(VHat^(m-1)*Uq^(-(3/2):ℝ)+Uq^a) ∧
            |partialU That (fun y => Real.log (LHat y)) qHat| ≤ C*Uq^(-1:ℝ) ∧
            |partialU That (partialU That rHat) qHat| ≤ C*Uq ∧
            |partialV That (fun y => Real.log (LHat y)) qHat|+
              |partialV That (fun y => Real.log (LHat y)) qcHat| ≤
              B'*(Uq^(a+1)+VHat^(m-1)*Uc^(-(1/2):ℝ)) ∧
            |clean q|+|clean qc| ≤ B*(Uq^(a+1)+|q.2|^(m-1)*Uc^(-(1/2):ℝ)) ∧
            partialV T (fun y => Real.log (L y)) q =
              Real.exp (H q.2)*partialV That (fun y => Real.log (LHat y)) qHat + derivWithin H J q.2 := by
  obtain ⟨UP,hUP,eP,heP,heP₀,Cγ,hCγ,Cd,hCd,Cr,hCr,Cu,hCu,lo,hlo,hi,hhi,C,hC,HP⟩ :=
    rr64B1_prescribedPowerPointwise hn hΛ A hA
  obtain ⟨UL,hUL,eL,heL,CL,hCL,J₀,hJ₀,HL⟩ := rr64B1_standingPowerLapseTrace hn hΛ
  obtain ⟨UG,hUG,eG,heG,M,hM,HG⟩ := rr64b1_prescribedApproximateGradient hn hΛ
  let U := min (1/2) (min UP (min UL UG))
  let e := min eP (min eL eG)
  let P := 1+C+hi
  have hP : 0 < P := by dsimp only [P]; positivity
  let CL' := 1+2*CL+2*(|Λ/2| * P+P^2)
  have hCL' : 0 < CL' := by dsimp only [CL']; positivity
  let B := max C CL'
  refine ⟨U,lt_min (by norm_num) (lt_min hUP (lt_min hUL hUG)),e,
    lt_min heP (lt_min heL heG),(min_le_left _ _).trans heP₀,
    Cγ,hCγ,Cd,hCd,Cr,hCr,Cu,hCu,lo,hlo,hi,hhi,C,hC,B,hC.trans_le (le_max_left _ _),J₀,hJ₀,?_⟩
  intro uIn hu V0 hV0 Ωb rb φb hSb hCb eps he c t d a b m β K S I X P₀ a₀
  have hTail : U ≤ min UP (min UL UG) := min_le_right _ _
  have hCut (W : ℝ) (hW : U ≤ W) : uIn ∈ Ico (-W) 0 :=
    ⟨(neg_le_neg hW).trans hu.1,hu.2⟩
  have hEps (W : ℝ) (hW : e ≤ W) : eps ∈ Ioo (0:ℝ) (min W (eps1 uIn)) :=
    ⟨he.1,he.2.trans_le (min_le_min hW le_rfl)⟩
  have hu' : -1 < uIn := by linarith only [hu.1,min_le_left (1/2:ℝ) (min UP (min UL UG))]
  have hIn : uIn < t := ((bn01_between_iff hu.2 hu' he.1).mpr (he.2.trans_le (min_le_right _ _))).1
  have heP' := hEps eP (min_le_left _ _)
  have heL' := hEps eL ((min_le_right _ _).trans (min_le_left _ _))
  have heG' := hEps eG ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨η,XL,Ωm,rm,φm,hMix,dev,hMax,hI,hID,hCI,hData,hCover,hSD,hStrip,hPower,hRows,hRad,hMetric,hPoint⟩ :=
    HP uIn (hCut UP (hTail.trans (min_le_left _ _))) V0 hV0 Ωb rb φb hSb hCb eps heP'
  refine ⟨η,XL,Ωm,rm,φm,hMix,dev,hMax,hI,hID,hCI,hData,hCover,hSD,hStrip,hPower,hRows,hRad,hMetric,hPoint,?_⟩
  let D := dev.domain
  let Ω := dev.lapse
  let r := dev.radius
  let φ := dev.scalar
  let F := fun p : ℝ × ℝ => (p.1,negativePowerChart b p.2)
  let T := F '' S
  let VC := fun x : ℝ => -(K*|x|^β)
  let uC := fun W : ℝ => -(|W|/K)^(1/β)
  let Q := fun p : ℝ × ℝ =>
    {q : ℝ × ℝ | q.1 ∈ Icc p.1 (uC p.2) ∧ VC q.1 ≤ q.2 ∧ q.2 ≤ p.2}
  let w := fun q : ℝ × ℝ => (q.1,negativePowerChart b⁻¹ q.2)
  let θ := fun v => Real.sqrt (r (uCurve d Λ v,v)) *
    partialV D φ (uCurve d Λ v,v) / partialV D r (uCurve d Λ v,v)
  let φC := fun u => φ (u,vCurve d Λ u)
  let Φ := phiA d Λ θ φC ∘ w
  let ψ := fun q => φ (w q)-Φ q
  let R := r ∘ w
  let L := fun q => Ω (w q)/(b*(-(w q).2)^(b-1))
  obtain ⟨source,z,hz,HChart⟩ :=
    HL uIn (hCut UL (hTail.trans ((min_le_right _ _).trans (min_le_left _ _))))
    V0 hV0 Ωb rb φb hSb hCb eps heL' dev.solution hI hID hStrip hSD hCI hData
  refine ⟨source,z,hz,?_⟩
  intro Vend J H₀ H χ Fhat That inv wHat rHat φHat LHat ψHat fHat gHat clean
  obtain ⟨hRD,hRI,hΩEq,hrEq,hφEq,hVend,hVend₀,hMap,hH,hEnd,hSmall,hTrace⟩ := HChart
  have hzV : z < Vend := hz.trans hVend
  have hSmallH (W : ℝ) (hW : W ∈ J) : |H W| ≤ Real.log 2 := (hSmall W hW).1
  obtain ⟨hThat,_,_,_⟩ := rr64b1_correctedPartials hzV hH hPower.2.1 hMap
  refine ⟨hRD,hRI,hΩEq,hrEq,hφEq,hH,hMap,hThat,hEnd,hSmall,?_⟩
  have he16 := heP'.2.le.trans ((min_le_left _ _).trans heP₀)
  have hc := b0c_sq_eq n hn
  obtain ⟨hc₀,hc₁⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have hShift := Rrx294.rrP_parameterShifts hc₀ hc₁ he.1.le he16
  have ha₀ : 3/4 ≤ a := hShift.2.2.2.1.le
  have ha₁ : a < 1 := hShift.2.2.2.2.1.trans_lt hc₁
  have hd : d ≠ 0 := sq_pos_iff.mp ((by norm_num : (0:ℝ) < 3/4).trans_le ha₀)
  have hb : 0 < b := sub_pos.mpr ha₁
  have hnR : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hm : 1 ≤ m := (le_div_iff₀ (by positivity : 0 < 2*b)).2 (by dsimp only [b]; linarith)
  have hmN : m ≤ n := by
    have hIndex : 1-c^2 = (2*(n:ℝ))⁻¹ := by rw [hc]; field_simp; ring
    have hGap : (2*(n:ℝ))⁻¹ ≤ b := by dsimp only [b,a,d]; linarith only [hIndex,hShift.2.2.2.2.1]
    apply (div_le_iff₀ (by positivity : 0 < 2*b)).2
    have H := mul_le_mul_of_nonneg_left hGap (show 0 ≤ 2*(n:ℝ) by positivity)
    rw [mul_inv_cancel₀ (by positivity : 2*(n:ℝ) ≠ 0)] at H
    linarith only [H]
  have hβ := (Riid288.curveC_exponents ha₀ ha₁).2.1
  have hβ1 : β ≤ 1 := by
    change 2-a*(a+1) ≤ 1
    nlinarith only [ha₀,sq_nonneg (a-(3/4:ℝ))]
  have ht : t < 0 := uEps_neg he.1
  obtain ⟨hK,_⟩ := firstStripPower_coefficient_uniform (c := c) (eps := eps) hΛ ha₀ ha₁
  have hT : T = {q : ℝ × ℝ | uIn ≤ q.1 ∧ q.1 ≤ t ∧ VC q.1 ≤ q.2 ∧ q.2 ≤ VC t} :=
    firstStripPower_eq_realFirstStrip hΛ hd ha₁ ht
  have hΦ := (HG uIn (hCut UG (hTail.trans ((min_le_right _ _).trans (min_le_right _ _))))
    V0 hV0 Ωb rb φb hSb hCb eps heG' hIn hI hID dev.solution hCI hData T subset_rfl hPower.2.1).1
  have hψ : ContDiffOn ℝ 2 ψ T := (hPower.2.2.2.2.1.of_le (by norm_num)).sub hΦ
  have hAbsD : |d| ≤ 1 := by rw [← sq_le_sq₀ (abs_nonneg _) zero_le_one,sq_abs,one_pow]; exact ha₁.le
  have hα : a*(a+1) ≤ 2 := by
    have H := mul_nonneg (sub_nonneg.mpr ha₁.le) (show 0 ≤ a+2 by positivity)
    nlinarith only [H]
  have hAbs (q : ℝ × ℝ) (hq : q ∈ T) : q.1 < 0 ∧ |q.1| ≤ 1 := by
    rw [hT] at hq
    have hq0 := hq.2.1.trans_lt ht
    exact ⟨hq0,by rw [abs_of_neg hq0]; linarith only [hq.1,hu']⟩
  have hRowsL (q : ℝ × ℝ) (hq : q ∈ T) :
      |L q| ≤ P*|q.1|^a ∧ |partialU T (φ ∘ w) q| ≤ P*|q.1|⁻¹ ∧
      |partialV T (φ ∘ w) q| ≤ P*(|q.2|^(m-1)*|q.1|^(-(1/2):ℝ)+|q.1|^(a+1)) := by
    have ⟨h0,h1⟩ := hAbs q hq
    have hC₁ : 1+C ≤ P := by dsimp only [P]; linarith only [hhi]
    have hC₂ : C ≤ P := by dsimp only [P]; linarith only [hhi]
    have hHi : hi ≤ P := by dsimp only [P]; linarith only [hC]
    have hPos : 0 < L q := hPower.2.2.2.2.2.1 q hq
    have hAsym := RiiOwnerB.duPhi_bound_of_asymptotic (abs_pos.mpr h0.ne) h1 hAbsD hα hC.le (hPoint q hq).1
    rw [Real.rpow_neg_one] at hAsym
    refine ⟨?_,hAsym.trans (mul_le_mul_of_nonneg_right hC₁ (inv_nonneg.mpr (abs_nonneg _))),?_⟩
    · rw [abs_of_pos hPos]
      exact (hMetric q hq).2.2.2.trans (mul_le_mul_of_nonneg_right hHi (by positivity))
    · exact (hPoint q hq).2.1.trans (mul_le_mul_of_nonneg_right hC₂ (by positivity))
  have hTrace' (u : ℝ) (hu' : u ∈ Icc uIn t) :
      |clean (u,negativePowerChart b (vCurveEps c Λ eps u))| ≤
        CL*|negativePowerChart b (vCurveEps c Λ eps u)|^(m-1)*|u|^(-(1/2):ℝ) :=
    (hTrace u hu').2
  have hClean := rr64B1_cleanLapseOnPowerStrip CL P hCL.le hP.le hΛ ha₀ ha₁ ht
    (fun V => derivWithin H J V) hPower hRowsL hTrace'
  intro q hq qc qHat qcHat VHat Uq Uc QHat W Y lo' hi' B'
  have hq' : q ∈ T := hq
  rw [hT] at hq'
  obtain ⟨s,⟨hs,hs'⟩,_⟩ := realFirstStrip_matchingPoint ht hK hβ hq'
  obtain ⟨hs₀,hSeg⟩ := realFirstStrip_horizontal ht hK hβ hq' hs hs'
  have hsID : uC q.2 = s := strip2B_realFirstStripMatchingTime hK hβ hs₀ hs'
  have hqc : qc ∈ T := by
    rw [hT]
    change (uC q.2,q.2) ∈ _
    rw [hsID]
    exact hSeg s ⟨hs.1,le_rfl⟩
  have hBoth : |clean q|+|clean qc| ≤ B*(Uq^(a+1)+|q.2|^(m-1)*Uc^(-(1/2):ℝ)) :=
    (hClean q hq).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have hP₁ := hPoint q hq
  have hPB : 0 ≤ B := hC.le.trans (le_max_left _ _)
  have hCB : C ≤ B := le_max_left _ _
  have hTransfer := rr64B1_correctedPointwise hzV hVend₀ hH hSmallH hMap hPower hm hmN
    hlo hhi hPB q qc hqc hq rfl (hAbs q hq).1 (hAbs qc hqc).1
    (hMetric q hq).1 (hMetric q hq).2.1 (hMetric q hq).2.2
    (hP₁.2.1.trans (mul_le_mul_of_nonneg_right hCB (by positivity)))
    (hP₁.2.2.1.trans (mul_le_mul_of_nonneg_right hCB (by positivity))) hBoth
  obtain ⟨hγ,hR,hL,hRval,hRU,hRUU,hφU,hLU,hφV,hφUV,hLjet,hRaw⟩ := hTransfer
  have hEnergy := rr64B1_correctedEnergiesOfDomain (a := a) hT hIn ht hK hβ hβ1
    hzV hH hSmallH hMap ψ hψ q hq
  obtain ⟨p,hp,hpEq⟩ := hq
  have hEq : q = F p := hpEq.symm
  have hUq : Uq = |p.1| := by
    change |q.1| = |(F p).1|
    rw [hEq]
  have hQc : qc.1 = uC (F p).2 := congrArg (fun x : ℝ × ℝ => uC x.2) hEq
  have hA1raw := (hRows p hp).1
  have hA2raw := (hRows p hp).2.1
  have hR0 := (hRad p hp).1
  have hR1 := (hRad p hp).2
  have hR0' : R q = r p := by rw [hEq]; exact hR0
  have hR1' : partialU T R q = partialU D r p := by rw [hEq]; exact hR1
  have hQr : (∫ V in VC q.1..q.2, (partialV T ψ (q.1,V))^2) +
      (∫ y in Q q, |y.1|⁻¹*(partialV T ψ y)^2 ∂(volume.prod volume)) ≤
        (1/2)*Uq^(RiiEps.energyOne m) := by rw [hEq,hUq]; exact hA1raw
  have hIr : (∫ x in q.1..qc.1, |x|^a*(partialU T ψ (x,q.2))^2) ≤
      (1/2)*Uq^(RiiEps.energyTwo m) := by rw [hEq,hQc,hUq]; exact hA2raw
  have hA1bound := (mul_le_mul_of_nonneg_left hQr (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by ring : 2*((1/2)*Uq^(RiiEps.energyOne m)) = Uq^(RiiEps.energyOne m))
  refine ⟨hEnergy.1.trans hA1bound,
    hEnergy.2.trans_le (hIr.trans (mul_le_of_le_one_left (by positivity) (by norm_num))),
    ?_,?_,hγ,hR,hL,?_,hφV,hφUV,?_,?_,hLjet,hBoth,hRaw⟩
  · change rHat qHat = R q at hRval
    rw [hRval,hR0',hUq]
    exact (hRows p hp).2.2.2.2.1
  · rw [hRU,hR1',hUq]
    exact (hRows p hp).2.2.2.2.2
  · rw [hφU]
    exact hP₁.1
  · rw [hLU]
    exact hP₁.2.2.2.1
  · rw [hRUU]
    exact hP₁.2.2.2.2

end CriticalCollapse.RrChainB
