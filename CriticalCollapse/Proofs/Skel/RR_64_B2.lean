module

public import CriticalCollapse.Proofs.Skel.RR_64_B2_SEAM
public import CriticalCollapse.Proofs.FrontierSIDES.Source

@[expose] public section

namespace CriticalCollapse.Skel

open Set Filter B0 B0x287 NCData Elem EpsChainB GammaCe Ri211 Rrx294 RrChainB RrChainC
open scoped Topology

set_option autoImplicit false
open GarfEight

/-- RR-64-B2 (Theorem C23 and RR64B-CLOSE §2.5). The C23 conclusions hold
on the common smaller range selected by RR-64-B1 and RR-64-B2-SIDES,
including the real-index cap 1/3184. The full-strip readings, closed-side
jets, and higher outgoing open-side jets have the original C23 weights. -/
def RR_64_B2 : Prop :=
  ∀ (n : ℕ) (Λ : ℝ) (hn : 4 ≤ n) (hΛ : Λ < 0),
    ∃ C > 0,
    ∀ (eta : ℝ) (hEta : eta ∈ Ioc (0 : ℝ) ((6*(n:ℝ)-1)/(160*(n:ℝ)^2))),
    let hRR64B1 := rr64B1_constructedSourceContract hn hΛ 0 le_rfl
    let U1 := hRR64B1.choose
    let e1 := hRR64B1.choose_spec.2.choose
    let hSIDES := FrontierSIDES.rr64b2Sides_source hn hΛ
    let hSIDESeta := hSIDES.choose_spec.2 eta hEta
    let US := hSIDESeta.choose
    let eS := hSIDESeta.choose_spec.2.choose
    let U := min U1 US
    let e := min (min e1 eS) (1/3184:ℝ)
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

end CriticalCollapse.Skel
