module

public import CriticalCollapse.Proofs.RrChainB.FirstStripConstructedContract
public import CriticalCollapse.Proofs.RrChainC.Bondi
public import CriticalCollapse.Proofs.BondiConv2.Formulas

@[expose] public section

namespace CriticalCollapse.Skel

open Set Geom NCData Elem EpsChainB Gcc258 LocRi191 B0 B0x287 RrChainC RrChainD
  DoubleNull GammaCe Rrx294 Ri211 RrChainB

set_option autoImplicit false

/-- The first-strip Bondi outputs use the same radial differentiation in the
power and corrected charts, with the two within-side readings at the seam. -/
def RR_F1_S1 : Prop :=
  ∀ (n : ℕ) (Λ : ℝ) (hn : 4 ≤ n) (hΛ : Λ < 0),
    let inherited := rr64B1_constructedSourceContract hn hΛ 0 le_rfl
    let U := inherited.choose
    let e := inherited.choose_spec.2.choose
    ∀ uIn ∈ Ico (-U) (0 : ℝ), ∀ V0 > 0,
    ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog (b0c n))
        (paperLapse n Ωb) (fun p => rb (toUV n p)) (fun p => φb (toUV n p)) → ∀ eps ∈ Ioo (0 : ℝ) (min e (eps1 uIn)),
      let c := b0c n
      let t := uEps eps
      let d := cEps c eps
      let b := 1 - d^2
      let m := 1 / (2*b)
      let I := regionIEps uIn t c Λ eps
      let S := firstStrip c Λ uIn eps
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
        let L := fun q => Ω (w q) / (b * (-(w q).2)^(b-1))
        let Vend := firstStripPowerV c eps (epsilonSeam c Λ eps)
        let seam := firstStripPowerV c eps t
        let H₀ := fun v => eps*(2-eps)*Real.log (2*partialV source.domain source.radius (t,v))
        let H := fun W => if seam < W then H₀ (outgoingPowerInverse m W)
          else H₀ (outgoingPowerInverse m seam)
        let χ := renormalizedV H Vend
        let Fhat := fun q : ℝ × ℝ => (q.1, χ q.2)
        let That := Fhat '' T
        ∀ z < seam,
          let J := Icc z Vend
          ContDiffOn ℝ 1 H J → MapsTo Prod.snd T J →
          let inv := Function.invFunOn χ J
          let wHat := fun q : ℝ × ℝ => (q.1, inv q.2)
          let rHat := R ∘ wHat
          let LHat := fun q => L (wHat q) * Real.exp (-H (inv q.2))
          let Dr := radialOperator T R
          let DrHat := fun side => radialOperator side rHat
          let left := S ∩ Prod.snd ⁻¹' Iic t
          let right := S ∩ Prod.snd ⁻¹' Ici t
          let γHat := fun side => Gt36.bondiGamma side LHat rHat
          let γbarHat := fun side => Gt36.bondiGammabar side rHat
          let φHat := P ∘ wHat
          (∀ q ∈ T, ∀ f : ℝ × ℝ → ℝ, DifferentiableOn ℝ f T →
            Dr f q = DrHat That (f ∘ wHat) (Fhat q)) ∧
          (∀ side ∈ ({left, right} : Set (Set (ℝ × ℝ))),
            let Tside := F '' side
            let Dside := Fhat '' Tside
            let radial := radialOperator Tside R
            ∀ q ∈ Tside, ∀ j : ℕ, j ≤ 3 →
              ((radial^[j]) P) q = ((DrHat Dside)^[j] φHat) (Fhat q) ∧
              ((radial^[j]) (Gt36.bondiGamma Tside L R)) q =
                ((DrHat Dside)^[j] (γHat Dside)) (Fhat q) ∧
              ((radial^[j]) (Gt36.bondiGammabar Tside R)) q =
                ((DrHat Dside)^[j] (γbarHat Dside)) (Fhat q) ∧
              ((radial^[j]) (partialU Tside P)) q =
                ((DrHat Dside)^[j] (partialU Dside φHat)) (Fhat q))

end CriticalCollapse.Skel
