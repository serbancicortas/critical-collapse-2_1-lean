module

public import CriticalCollapse.Proofs.Skel.RR_64_B2
public import CriticalCollapse.Proofs.RrChainA.SignedRegionILapseSource
public import CriticalCollapse.Proofs.RrChainC.MatchingCurveClosed
public import CriticalCollapse.Proofs.RrChainC.FirstStripAnomalyTransport

@[expose] public section

namespace CriticalCollapse.Skel

open Set Filter MeasureTheory Geom NCData Elem EpsChainB Gcc258 LocRi191 B0 B0x287
  RrChainA RrChainC RrChainD RrChainB DoubleNull GammaCe Prio12 Rrx294 Ri211 GarfEight Gt36
open scoped Topology

set_option autoImplicit false

/-- RR-F1-CH (RR-F1-DOWNSTREAM §3.2 and §3.4). The prescribed
development carries the first-order estimates and the C23 estimates
in the corrected gauge, the matching-curve lapse readings, the exact
lapse transport, and the chart-invariant Bondi readings. -/
def RR_F1_CH : Prop :=
  ∀ (n : ℕ) (Λ : ℝ) (hn : 4 ≤ n) (hΛ : Λ < 0),
    ∃ C23 > 0,
    ∀ (eta : ℝ) (hEta : eta ∈ Ioc (0 : ℝ) ((6*(n:ℝ)-1)/(160*(n:ℝ)^2))),
    let L1 := rrF1L1_source hn hΛ
    let params := rrP_source hn hΛ hEta.1
    let cut := params.choose_spec.2.2.choose_spec.2.choose_spec.2.choose_spec.2
    let hRR64B1 := rr64B1_constructedSourceContract hn hΛ 0 le_rfl
    let U1 := hRR64B1.choose
    let e1 := hRR64B1.choose_spec.2.choose
    let hSIDES := FrontierSIDES.rr64b2Sides_source hn hΛ
    let hSIDESeta := hSIDES.choose_spec.2 eta hEta
    let US := hSIDESeta.choose
    let eS := hSIDESeta.choose_spec.2.choose
    let U2 := min U1 US
    let e2 := min (min e1 eS) (1/3184:ℝ)
    let U := min (min params.choose L1.choose_spec.2.choose) U2
    let e := min (min cut.choose L1.choose_spec.2.choose_spec.2.choose) e2
    ∃ Cγ > 0, ∃ Cd > 0, ∃ Cr > 0, ∃ Cu > 0,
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
          (∀ q ∈ T,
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
              Real.exp (H q.2)*partialV That (fun y => Real.log (LHat y)) qHat + derivWithin H J q.2) ∧
            let B := S
            let σ := firstStripPowerV c eps t
            let P := fun p : ℝ × ℝ => (p.1,negativePowerChart b p.2)
            let F := Fhat
            let Φ := φ ∘ w
            let O := L
            let ΩHat := LHat
            let Lbar := fun q => Real.log (O q)
            let L := fun q => Lbar q-H q.2
            let LHat := fun q => Real.log (ΩHat q)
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
              |rVV q| ≤ C23*(U^(2*d^2+3)+U^(d^2+2)*V^(m-1)*Y^(-(1/2):ℝ)+V^(2*m-2)) ∧
              |φVV q| ≤ C23*(V^(m-2)+U^(2*d^2+5/2)) ∧
              |φuVV q| ≤ C23*(U^(-(3/2):ℝ)*V^(m-2)+U^(2*d^2+1)) ∧
              |LuV q| ≤ C23*(U^(d^2)+V^(m-1)*U^(-(3/2):ℝ)) ∧
              |ruuV q| ≤ C23*U^(d^2) ∧
              |ruVV q| ≤ C23*(U^(2*d^2+2)+U^(d^2+1)*V^(m-1)*Y^(-(1/2):ℝ)) ∧
              |LuVV q| ≤ C23*(U^(2*d^2+1)+U^(-(3/2):ℝ)*V^(m-2))) ∧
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
                |Vhat (Vhat LHat) p| ≤ C23*(U^(2*d^2+2)+V^(m-2)*Y^(-(1/2):ℝ)) ∧
                |Vhat (Vhat (Vhat rHat)) p| ≤
                  C23*(U^(3*d^2+4)+U^(d^2+2)*V^(m-2)*Y^(-(1/2):ℝ)+V^(2*m-3)) ∧
                |Real.sqrt (rHat p)*Vhat (Vhat (Vhat φHat)) p| ≤
                  C23*(U^(3*d^2+7/2)+V^(m-3)+V^(m-2)*Y^(-(1/2):ℝ)*U^(d^2+3/2)) ∧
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
                  C23*(U^(3*d^2+3)+V^(m-2)*Y^(-(1/2):ℝ)+V^(m-3)*U^(-(1/2):ℝ)) ∧
                |Vhat (Vhat (Vhat (Vhat rHat))) p| ≤
                  C23*(U^(4*d^2+5)+U^(d^2+2)*V^(m-2)*Y^(-(1/2):ℝ)+V^(m-3)) ∧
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
                Real.exp (-3*H q.2)*(2*d*iteratedDerivWithin 3 (chartPhi d m s) A q.2) = 0) ∧
            (∀ right : Bool,
              let S := if right then BrightClosed else BleftClosed
              let I := if right then Jright else Jleft
              let Tside := P '' S
              let D := F '' Tside
              IsDoubleNullSolution 3 Λ D ΩHat rHat φHat ∧
              ∀ q ∈ Tside,
                let qc := (uC q.2,q.2)
                let p := F q
                let Q := fun y => (Λ/2)*O y-partialU Tside Φ y*partialV Tside Φ y
                (∀ k : ℕ, 1 ≤ k → k ≤ 3 →
                  ((partialV Tside)^[k] Lbar) q-iteratedDerivWithin k H I q.2 =
                    ((partialV Tside)^[k] Lbar) qc-iteratedDerivWithin k H I q.2 +
                      ∫ x in qc.1..q.1, ((partialV Tside)^[k-1] Q) (x,q.2)) ∧
                (∀ k : ℕ, k ≤ 3 →
                  let radial := radialOperator Tside R
                  let radialHat := radialOperator D rHat
                  (radialHat^[k] (bondiGamma D ΩHat rHat)) p =
                    (radial^[k] (bondiGamma Tside O R)) q ∧
                  (radialHat^[k] (bondiGammabar D rHat)) p =
                    (radial^[k] (bondiGammabar Tside R)) q ∧
                  (radialHat^[k] φHat) p = (radial^[k] Φ) q ∧
                  (radialHat^[k] (partialU D φHat)) p = (radial^[k] (partialU Tside Φ)) q)) ∧
            (∀ right : Bool,
              let S := if right then BrightClosed else BleftClosed
              let Tside := P '' S
              let D := F '' Tside
              ∀ s ∈ Icc uIn t,
                let q := P (s,vCurveEps c Λ eps s)
                q ∈ Tside →
                let p := F q
                let V := |q.2|
                let X := |s|
                let M := fun W : ℝ => Real.log (1+|W|^m*X^(-(1/2):ℝ))
                let lead := 4*d^2*iteratedDerivWithin 3 M (Iio 0) q.2
                |partialV D LHat p| ≤ C23*V^(m-1)*X^(-(1/2):ℝ) ∧
                |partialV D (partialV D LHat) p| ≤ C23*V^(m-2)*X^(-(1/2):ℝ) ∧
                |((partialV D)^[3] LHat) p-Real.exp (-3*H q.2)*lead| ≤
                  C23*V^(m-2)*X^(-(1/2):ℝ))

end CriticalCollapse.Skel
