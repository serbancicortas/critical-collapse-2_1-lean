module

public import CriticalCollapse.Proofs.RrChainB.FirstStripConstructedContract

@[expose] public section

namespace CriticalCollapse.Skel

open Set Geom NCData Elem EpsChainB Gcc258 LocRi191 B0 B0x287 RrChainC RrChainD
  DoubleNull GammaCe Rrx294 Ri211 RrChainB

set_option autoImplicit false

/-- F-A in the unrenormalized power chart, with the three reviewed sharp
failures on the upper null edge of the first strip. -/
def RR_F1_FA : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (Λ : ℝ), Λ < 0 →
    ∃ U > 0, ∃ e > 0, e ≤ 1 / (200 * (n : ℝ)^2) ∧ ∃ k > 0, ∃ δ₀ > 0, ∃ C > 0,
    ∀ uIn ∈ Ico (-U) (0 : ℝ), ∀ δ ∈ Ioo (0 : ℝ) δ₀,
    ∀ V0 > 0,
    ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog (b0c n))
        (paperLapse n Ωb) (fun p => rb (toUV n p)) (fun p => φb (toUV n p)) →
    (∀ eps ∈ Ioo (0 : ℝ) (min e (eps1 uIn)),
      let c := b0c n
      let t := uEps eps
      let d := cEps c eps
      let a := d^2
      let b := 1-a
      let m := 1/(2*b)
      let I := regionIEps uIn t c Λ eps
      let S := firstStrip c Λ uIn eps
      let Vend := firstStripPowerV c eps (epsilonSeam c Λ eps)
      let seam := firstStripPowerV c eps t
      let F := fun q : ℝ × ℝ => (q.1, negativePowerChart b q.2)
      let T := F '' S
      let w := fun q : ℝ × ℝ => (q.1, negativePowerChart b⁻¹ q.2)
      ∀ (Ω r φ : ℝ × ℝ → ℝ)
        (source : NonCollapsingSolutionData t (epsilonSeam c Λ eps) eps Λ),
        source.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn →
        source.domainEps = I →
        EqOn Ω source.OmegaEpsSq I → EqOn r source.radiusEps I → EqOn φ source.phiEps I →
        IsDoubleNullSolution 2 Λ (I ∪ S) Ω r φ →
        IsDoubleNullSolution 3 Λ S Ω r φ →
        HasCenterData I (phiCenterLog d) Ω r φ →
        (∀ v, (t,v) ∈ I → r (t,v) = rb (toUV n (t,v)) ∧
          φ (t,v) = (1-eps)*φb (toUV n (t,v))) →
        let R := r ∘ w
        let P := φ ∘ w
        let H₀ := fun v => eps*(2-eps)*Real.log (2*partialV source.domain source.radius (t,v))
        let H := fun W => if seam < W then H₀ (outgoingPowerInverse m W)
          else H₀ (outgoingPowerInverse m seam)
        ∀ z < seam,
          let J := Icc z Vend
          ContDiffOn ℝ 1 H J → MapsTo Prod.snd T J →
          ∀ q ∈ T, q.1 = uIn →
            let Y := |uIn|
            let V := |q.2|
            let UC := (V / (curveCoeffEps c Λ eps)^b)^(1/(2-alphaC d))
            let B := C*(1 + eps*Y^(-c^2-1))
            |partialV T (partialV T R) q| ≤
              B*(Y^(2*a+3) + Y^(a+2)*V^(m-1)*UC^(-(1/2):ℝ) + V^(2*m-2)) ∧
            |partialU T (partialV T (partialV T R)) q| ≤
              B*(Y^(2*a+2) + Y^(a+1)*V^(m-1)*UC^(-(1/2):ℝ)) ∧
            |Real.sqrt (R q)*partialV T (partialV T P) q| ≤
              B*(Y^(2*a+5/2) + V^(m-2))) ∧
    (∃ eF > 0,
      ∀ eps ∈ Ioo (0 : ℝ) (min (min e eF) (eps1 uIn)),
        let c := b0c n
        let t := uEps eps
        let d := cEps c eps
        let a := d^2
        let b := 1-a
        let m := 1/(2*b)
        let I := regionIEps uIn t c Λ eps
        let S := firstStrip c Λ uIn eps
        let Vend := firstStripPowerV c eps (epsilonSeam c Λ eps)
        let seam := firstStripPowerV c eps t
        let F := fun q : ℝ × ℝ => (q.1, negativePowerChart b q.2)
        let T := F '' S
        let w := fun q : ℝ × ℝ => (q.1, negativePowerChart b⁻¹ q.2)
        ∀ (Ω r φ : ℝ × ℝ → ℝ)
          (source : NonCollapsingSolutionData t (epsilonSeam c Λ eps) eps Λ),
          source.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn →
          source.domainEps = I →
          EqOn Ω source.OmegaEpsSq I → EqOn r source.radiusEps I → EqOn φ source.phiEps I →
          IsDoubleNullSolution 2 Λ (I ∪ S) Ω r φ →
          IsDoubleNullSolution 3 Λ S Ω r φ →
          HasCenterData I (phiCenterLog d) Ω r φ →
          (∀ v, (t,v) ∈ I → r (t,v) = rb (toUV n (t,v)) ∧
            φ (t,v) = (1-eps)*φb (toUV n (t,v))) →
          let R := r ∘ w
          let P := φ ∘ w
          let H₀ := fun v => eps*(2-eps)*Real.log (2*partialV source.domain source.radius (t,v))
          let H := fun W => if seam < W then H₀ (outgoingPowerInverse m W)
            else H₀ (outgoingPowerInverse m seam)
          let χ := renormalizedV H Vend
          let That := (fun q : ℝ × ℝ => (q.1,χ q.2)) '' T
          ∀ z < seam,
            let J := Icc z Vend
            ContDiffOn ℝ 1 H J → MapsTo Prod.snd T J →
            let inv := Function.invFunOn χ J
            let φHat := fun q : ℝ × ℝ => P (q.1, inv q.2)
            let u := -min |uIn| ((δ*eps)^(1/(c^2+1)))
            let p := (u, Vend)
            let X := |u|
            let W := |Vend|
            let UC := |t|
            let rTarget := X^(2*a+3) + X^(a+2)*W^(m-1)*UC^(-(1/2):ℝ) + W^(2*m-2)
            let mixedTarget := X^(2*a+2) + X^(a+1)*W^(m-1)*UC^(-(1/2):ℝ)
            let phiTarget := X^(2*a+5/2) + W^(m-2)
            p ∈ T ∧ uIn < u ∧ u < t ∧ W > 0 ∧
            X^(c^2+1) ≤ δ*eps ∧
            k*X^(c^2+3/2) ≤ Real.sqrt (R p)*|partialV T P p| ∧
            k*eps*X^(c^2+3/2) ≤
              |derivWithin H J Vend * (Real.sqrt (R p)*partialV T P p)| ∧
            Real.sqrt (R p)*partialV T (partialV T P) p =
              Real.exp (2*H Vend)*Real.sqrt (R p)*
                partialV That (partialV That φHat) (u, χ Vend) +
              derivWithin H J Vend * (Real.sqrt (R p)*partialV T P p) ∧
            let failureRatio := k*eps / X^(c^2+1)
            k/δ ≤ failureRatio ∧
            failureRatio*rTarget ≤ partialV T (partialV T R) p ∧
            failureRatio*mixedTarget ≤ |partialU T (partialV T (partialV T R)) p| ∧
            failureRatio*phiTarget ≤ |Real.sqrt (R p)*partialV T (partialV T P) p|)

end CriticalCollapse.Skel
