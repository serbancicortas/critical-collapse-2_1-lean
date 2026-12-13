module

public import CriticalCollapse.Proofs.Skel.SEAM_C3_S1
public import CriticalCollapse.Proofs.RrChainC.FirstStripActualSeamJumps
public import CriticalCollapse.Proofs.RrChainC.CorrectedBondiTraces

@[expose] public section

namespace CriticalCollapse.Skel

open Set Filter B0 B0x287 NCData Elem EpsChainB GammaCe Ri211 Rrx294 RrChainB RrChainC Gt36
open scoped Topology

set_option autoImplicit false

/-- RR-64-B2-SEAM (C23 §5.5 and RR64B-CLOSE §2.5). The seven
continuous corrected readings, the signed jumps, and the matched
Bondi traces on the prescribed first strip. -/
def RR_64_B2_SEAM : Prop :=
  ∀ (n : ℕ) (Λ : ℝ) (hn : 4 ≤ n) (hΛ : Λ < 0),
    ∃ C > 0,
    let hRR64B1 := rr64B1_constructedSourceContract hn hΛ 0 le_rfl
    let U := hRR64B1.choose
    let e := hRR64B1.choose_spec.2.choose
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
    let rHat := R ∘ wHat
    let φHat := Φ ∘ wHat
    let ΩHat := fun q => O (wHat q)*Real.exp (-H (inv q.2))
    let LHat := fun q => Real.log (ΩHat q)
    ContDiffOn ℝ 1 H J → MapsTo Prod.snd T J →
    let Bleft := B ∩ Prod.snd ⁻¹' Iio t
    let Bright := B ∩ Prod.snd ⁻¹' Ioi t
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
    ContinuousOn rVV T ∧
    ContinuousOn φVV T ∧
    ContinuousOn φuVV T ∧
    ContinuousOn LuV T ∧
    ContinuousOn ruuV T ∧
    ContinuousOn ruVV T ∧
    ContinuousOn LuVV T ∧
    let dLOpen := (F ∘ P) '' Bleft
    let dROpen := (F ∘ P) '' Bright
    let dLClosed := (F ∘ P) '' closure Bleft
    let dRClosed := (F ∘ P) '' closure Bright
    let lapse₂ := fun D => (partialV D)^[2] LHat
    let radius₃ := fun D => (partialV D)^[3] rHat
    let scalar₃ := fun D q => Real.sqrt (rHat q)*((partialV D)^[3] φHat) q
    let lapseMixed := fun D => partialU D (lapse₂ D)
    let δ := (2*m*|σ|^(2*m-1))^2*(eps*(2-eps)*|Λ|/2)
    let h₂ := fun I => iteratedDerivWithin 2 H I σ
    derivWithin H Jleft σ = 0 ∧ derivWithin H Jright σ = 0 ∧
    h₂ Jright-h₂ Jleft = δ ∧
    (∀ S ∈ ({Bleft,Bright} : Set (Set (ℝ × ℝ))),
      let D := F '' (P '' S)
      ∀ q ∈ P '' S,
        partialV D (partialV D (rHat)) (F q) = rVV q ∧
        (Real.sqrt (rHat (F q)) * partialV D (partialV D (φHat)) (F q)) = φVV q ∧
        partialU D (partialV D (partialV D (φHat))) (F q) = φuVV q ∧
        partialU D (partialV D (LHat)) (F q) = LuV q ∧
        partialU D (partialU D (partialV D (rHat))) (F q) = ruuV q ∧
        partialU D (partialV D (partialV D (rHat))) (F q) = ruVV q ∧
        partialU D (partialV D (partialV D (LHat))) (F q) = LuVV q) ∧
    ∀ p ∈ B ∩ Prod.snd ⁻¹' {t},
      let q := P p
      let qHat := F q
      let leftTrace := fun f x => Tendsto (f dLOpen) (𝓝[dLOpen] qHat) (𝓝 x)
      let rightTrace := fun f x => Tendsto (f dROpen) (𝓝[dROpen] qHat) (𝓝 x)
      let limitL := fun I => (g q)^2*(((partialV T)^[2] Lbar) q-h₂ I)
      let limitR := fun I => (g q)^3*(((partialV T)^[3] R) q-h₂ I*partialV T R q)
      let limitφ := fun I => Real.sqrt (R q)*(g q)^3*
        (((partialV T)^[3] Φ) q-h₂ I*partialV T Φ q)
      leftTrace lapse₂ (limitL Jleft) ∧ rightTrace lapse₂ (limitL Jright) ∧
      leftTrace radius₃ (limitR Jleft) ∧ rightTrace radius₃ (limitR Jright) ∧
      leftTrace scalar₃ (limitφ Jleft) ∧ rightTrace scalar₃ (limitφ Jright) ∧
      leftTrace lapseMixed (LuVV q) ∧ rightTrace lapseMixed (LuVV q) ∧
      (qHat ∈ dLClosed →
        lapse₂ dLClosed qHat = limitL Jleft ∧ radius₃ dLClosed qHat = limitR Jleft ∧
        scalar₃ dLClosed qHat = limitφ Jleft ∧ lapseMixed dLClosed qHat = LuVV q) ∧
      (qHat ∈ dRClosed →
        lapse₂ dRClosed qHat = limitL Jright ∧ radius₃ dRClosed qHat = limitR Jright ∧
        scalar₃ dRClosed qHat = limitφ Jright ∧ lapseMixed dRClosed qHat = LuVV q) ∧
      limitL Jright-limitL Jleft = -(g q)^2*δ ∧
      limitR Jright-limitR Jleft = -(g q)^3*δ*partialV T R q ∧
      limitφ Jright-limitφ Jleft = -(g q)^3*δ*Real.sqrt (R q)*partialV T Φ q ∧
      (let U := |q.1|
       let W := |qHat.2|
       |limitL Jright-limitL Jleft| ≤ C*eps*|t|^(2*d^2) ∧
       |limitR Jright-limitR Jleft| ≤ C*eps*|t|^(2*d^2)*(U^(d^2+2)+W^(2*m-1)) ∧
       |limitφ Jright-limitφ Jleft| ≤ C*eps*|t|^(2*d^2)*(W^(m-1)+U^(d^2+3/2))) ∧
      (∀ S ∈ ({Bleft,Bright} : Set (Set (ℝ × ℝ))), ∀ k : ℕ, k ≤ 3 →
        let D := F '' (P '' S)
        let radialHat := radialOperator D rHat
        let radial := radialOperator T R
        Tendsto (radialHat^[k] (bondiGamma D ΩHat rHat)) (𝓝[D] qHat)
          (𝓝 ((radial^[k] (bondiGamma T O R)) q)) ∧
        Tendsto (radialHat^[k] (bondiGammabar D rHat)) (𝓝[D] qHat)
          (𝓝 ((radial^[k] (bondiGammabar T R)) q)) ∧
        Tendsto (radialHat^[k] φHat) (𝓝[D] qHat) (𝓝 ((radial^[k] Φ) q)) ∧
        Tendsto (radialHat^[k] (partialU D φHat)) (𝓝[D] qHat)
          (𝓝 ((radial^[k] (partialU T Φ)) q)))

end CriticalCollapse.Skel
