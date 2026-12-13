module

public import CriticalCollapse.Proofs.NonColl.FirstStripSeamSource

@[expose] public section

namespace CriticalCollapse.Skel

open Set Filter B0 B0x287 NCData Elem EpsChainB GammaCe Ri211 Rrx294 RrChainB RrChainC
open scoped Topology

set_option autoImplicit false

/-- SEAM-C3-S1 (RR64B-CLOSE §2.2 and §2.4). The C23 side estimates and
the prescribed Region I and first-strip solution give a common classical
physical seam, including the one-sided endpoint jets. -/
def SEAM_C3_S1 : Prop :=
  ∀ (n : ℕ) (Λ : ℝ) (hn : 4 ≤ n) (hΛ : Λ < 0) (A : ℝ) (hA : 0 ≤ A),
    let hRR64B1 := rr64B1_constructedSourceContract hn hΛ A hA
    let U := hRR64B1.choose
    let e := hRR64B1.choose_spec.2.choose
    -- RR-64-B2-SIDES on the inherited B1 range.
    ∀ C : ℝ, 0 < C →
    (∀ uIn ∈ Ico (-U) 0, ∀ V₀ > 0,
        ∀ Ωb rb φb : ℝ × ℝ → ℝ,
          IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb →
          HasCenterData (b0D uIn) (phiCenterLog (b0c n))
            (paperLapse n Ωb) (fun p => rb (toUV n p)) (fun p => φb (toUV n p)) →
        ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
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
        let b := 1-(cEps c eps)^2
        let m := 1/(2*b)
        let Vend := firstStripPowerV c eps (epsilonSeam c Λ eps)
        let J := Icc z Vend
        let H₀ := fun v => eps*(2-eps)*Real.log (2*partialV source.domain source.radius (t,v))
        let H := fun W => if firstStripPowerV c eps t < W then H₀ (outgoingPowerInverse m W)
          else H₀ (outgoingPowerInverse m (firstStripPowerV c eps t))
        let χ := renormalizedV H Vend
        let P := fun p : ℝ × ℝ => (p.1,negativePowerChart b p.2)
        let F := fun q : ℝ × ℝ => (q.1,χ q.2)
        let inv := Function.invFunOn χ J
        let back := fun q : ℝ × ℝ => (q.1,negativePowerChart b⁻¹ (inv q.2))
        let R := r ∘ back
        let Φ := φ ∘ back
        let O := fun q => Ω (back q)/(b*(-(back q).2)^(b-1))*Real.exp (-H (inv q.2))
        let d := cEps c eps
        let K := (curveCoeffEps c Λ eps)^b
        let β := 2-alphaC d
        let curveU := fun W : ℝ => -(|inv W| /K)^(1/β)
        let left := (F ∘ P) '' (B ∩ Prod.snd ⁻¹' Iio t)
        let right := (F ∘ P) '' (B ∩ Prod.snd ⁻¹' Ioi t)
        let Lhat := fun q => Real.log (O q)
        ContDiffOn ℝ 1 H J → MapsTo Prod.snd (P '' B) J →
        ∀ D ∈ ({left,right} : Set (Set (ℝ × ℝ))), ∀ q ∈ D,
          let Dᵤ := partialU D
          let V := partialV D
          let U := |q.1|
          let W := |q.2|
          let Uc := |curveU q.2|
          |V (V R) q| ≤ C*(U^(2*d^2+3) + U^(d^2+2)*W^(m-1)*Uc^(-(1/2):ℝ) + W^(2*m-2)) ∧
          |Real.sqrt (R q) * V (V Φ) q| ≤ C*(W^(m-2) + U^(2*d^2+5/2)) ∧
          |Dᵤ (V (V Φ)) q| ≤ C*(U^(-(3/2):ℝ)*W^(m-2) + U^(2*d^2+1)) ∧
          |Dᵤ (V Lhat) q| ≤ C*(U^(d^2) + W^(m-1)*U^(-(3/2):ℝ)) ∧
          |Dᵤ (Dᵤ (V R)) q| ≤ C*(U^(d^2)) ∧
          |Dᵤ (V (V R)) q| ≤ C*(U^(2*d^2+2) + U^(d^2+1)*W^(m-1)*Uc^(-(1/2):ℝ)) ∧
          |Dᵤ (V (V Lhat)) q| ≤ C*(U^(2*d^2+1) + U^(-(3/2):ℝ)*W^(m-2)) ∧
          |V (V Lhat) q| ≤ C*(U^(2*d^2+2) + W^(m-2)*Uc^(-(1/2):ℝ)) ∧
          |V (V (V R)) q| ≤ C*(U^(3*d^2+4) + U^(d^2+2)*W^(m-2)*Uc^(-(1/2):ℝ) + W^(2*m-3)) ∧
          |Real.sqrt (R q) * V (V (V Φ)) q| ≤ C*(U^(3*d^2+7/2) + W^(m-3) + W^(m-2)*Uc^(-(1/2):ℝ)*U^(d^2+3/2)) ∧
          |V (V (V Lhat)) q| ≤ C*(U^(3*d^2+3) + W^(m-2)*Uc^(-(1/2):ℝ) + W^(m-3)*U^(-(1/2):ℝ)) ∧
          |V (V (V (V R))) q| ≤ C*(U^(4*d^2+5) + U^(d^2+2)*W^(m-2)*Uc^(-(1/2):ℝ) + W^(m-3))) →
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
    let P := fun p : ℝ × ℝ => (p.1,negativePowerChart b p.2)
    ContDiffOn ℝ 1 H J → MapsTo Prod.snd (P '' B) J →
    ∀ δ r₀ u₀ v₀ : ℝ, 0 < δ → 0 < r₀ → 0 < u₀ → 0 < v₀ →
    let Q := B ∩ Prod.snd ⁻¹' Icc (t-δ) (t+δ)
    IsCompact Q →
    (∀ p ∈ Q, r₀ ≤ r p ∧ u₀ ≤ |p.1| ∧ v₀ ≤ |p.2|) →
    ∃ δ' ∈ Ioc 0 δ,
      let S := B ∩ Prod.snd ⁻¹' Icc (t-δ') (t+δ')
      let logΩ := fun p => Real.log (Ω p)
      let left := S ∩ Prod.snd ⁻¹' Iio t
      let right := S ∩ Prod.snd ⁻¹' Ioi t
      ContDiffOn ℝ 3 r S ∧ ContDiffOn ℝ 3 φ S ∧ ContDiffOn ℝ 3 logΩ S ∧
      ∀ D ∈ ({left,right} : Set (Set (ℝ × ℝ))), ∀ p ∈ B ∩ Prod.snd ⁻¹' {t},
        (∀ k : ℕ, 1 ≤ k → k ≤ 3 →
          Tendsto ((partialV D)^[k] φ) (𝓝[D] p) (𝓝 (((partialV S)^[k] φ) p)) ∧
          Tendsto ((partialV D)^[k] logΩ) (𝓝[D] p) (𝓝 (((partialV S)^[k] logΩ) p))) ∧
        (∀ k : ℕ, 1 ≤ k → k ≤ 4 →
          Tendsto ((partialV D)^[k] r) (𝓝[D] p) (𝓝 (((partialV S)^[k] r) p))) ∧
        (∀ i j : ℕ, i+j ≤ 3 →
          Tendsto ((partialU D)^[i] ((partialV D)^[j] r)) (𝓝[D] p)
            (𝓝 (((partialU S)^[i] ((partialV S)^[j] r)) p)) ∧
          Tendsto ((partialU D)^[i] ((partialV D)^[j] φ)) (𝓝[D] p)
            (𝓝 (((partialU S)^[i] ((partialV S)^[j] φ)) p)) ∧
          Tendsto ((partialU D)^[i] ((partialV D)^[j] logΩ)) (𝓝[D] p)
            (𝓝 (((partialU S)^[i] ((partialV S)^[j] logΩ)) p)))

end CriticalCollapse.Skel
