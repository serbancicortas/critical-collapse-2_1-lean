module

public import CriticalCollapse.Proofs.O2Chain.D2BackgroundThetaIntegral
public import CriticalCollapse.Proofs.RrChainB.FirstStripConstructedContract

@[expose] public section

namespace CriticalCollapse.Skel

open Set MeasureTheory B0 B0x287 Elem Geom O2Chain
set_option autoImplicit false

/-- The damped relative-lapse contribution with the corrected background Bondi derivative. -/
def BTHETA : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (Λ : ℝ), Λ < 0 →
    ∀ CΘ CW Ca epsP4 : ℝ, 0 < CΘ → 0 < CW → 0 < Ca → 0 < epsP4 →
    let εBG := min epsP4 (1 / 20)
    ∀ η > (0 : ℝ),
    let θ := η / (40 * (n : ℝ))
    θ ≤ 1 / 3 →
    ∃ U > 0, ∃ C > 0,
    ∀ uIn ∈ Ico (-U) 0, ∀ V0 > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog (b0c n))
        (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n) →
      ∀ ε ∈ Ioc 0 εBG,
      let c := b0c n
      let d := NCData.cEps c ε
      let S := RrChainC.firstStrip c Λ uIn ε
      let D := b0D uIn
      let Ω := paperLapse n Ωb
      let r := rb ∘ toUV n
      let φ := φb ∘ toUV n
      let γ := Model2.renormLapse D Ω r
      ∀ (De : Set (ℝ × ℝ)) (Ωe re φe : ℝ × ℝ → ℝ),
      S ⊆ De → IsDoubleNullSolution 2 Λ De Ωe re φe →
      ∀ p ∈ S,
      let uC := uCurve d Λ p.2
      let x := |p.1|
      let b := |uC|
      let V := |b0Vchart n p.2|
      let X := fun s : ℝ => s ^ (c ^ 2 + 2)
      let Y := V ^ (2 * (n : ℝ) - 1)
      let ell := fun s : ℝ => 1 + Real.log (1 / s)
      let z := fun s : ℝ => (-s, p.2)
      let γe := Model2.renormLapse De Ωe re
      let a := fun s : ℝ => γe (z s) / γ (z s) - 1
      let Θ := fun s : ℝ => bondiRadial D r (bondiRadial D r φ) (z s)
      let W := fun s : ℝ =>
        (partialV De re (z s) / partialV De re p) ^ 2 * |Λ| * γ (z s) * r (z s)
      let RII := fun s : ℝ =>
        (X s) ^ (-(2 : ℝ)) * b ^ (-(1 / 2 : ℝ)) * V ^ ((n : ℝ) - 1) *
          (s ^ (c ^ 2 + 1) + s ^ (-(1 / 2 : ℝ)) * V ^ ((n : ℝ) - 1))
      (∀ t ∈ Icc p.1 uC, (t, p.2) ∈ S) →
      (∀ s ∈ Icc b x,
        |Θ s| ≤ CΘ * (s ^ (-(2 : ℝ)) +
          s ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(3 / 2 : ℝ)) * min 1 ((Y / X s) ^ 2) +
          (if Y < X s then RII s else 0)) ∧
        W s ≤ CW * ((X s + Y) * X s / ((X x + Y) ^ 2 * s)) ∧
        |a s| ≤ Ca * ε * ell s) →
      let I := Ca * ε * (∫ s in b..x, Real.sqrt (s / x) * W s * ell s * |Θ s|)
      I ≤ C * ε * (ell x * x ^ (-(2 : ℝ)) + V * x ^ (-(9 : ℝ))) ∧
      I ≤ C * ε * (x ^ (-2 - η) + V * x ^ (-(10 : ℝ)))

end CriticalCollapse.Skel
