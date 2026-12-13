module

public import CriticalCollapse.Proofs.RrChainB.FirstStripConstructedContract
public import CriticalCollapse.Proofs.O2Chain.ChartConversion
public import CriticalCollapse.Proofs.EpsChainB.Bootstrap
public import CriticalCollapse.Proofs.O2Chain.BondiTransport

@[expose] public section

namespace CriticalCollapse.Skel

open Set B0 B0x287 Elem Geom NCData O2Chain Rrx294

set_option autoImplicit false

/-- The second radial scalar difference with the retained first-strip transport weights. -/
def RIIE1_D2SHARP : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (Λ : ℝ), Λ < 0 →
    let c := b0c n
    let α := alphaC c
    ∃ η₀ > 0, η₀ ≤ (2 - α) / 40 ∧
    ∀ η ∈ Ioc 0 η₀,
    let θ := η / (40 * (n : ℝ))
    ∀ B > 0,
    ∃ C > 0, ∃ U > 0, ∃ E > 0, E ≤ 1 / (200 * (n : ℝ)^2) ∧
    ∀ uIn ∈ Ico (-U) 0, ∀ V₀ > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog c)
        (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n) →
    ∀ ε ∈ Ioo 0 (min E (eps1 uIn)),
      let cε := cEps c ε
      let S := RrChainC.firstStrip c Λ uIn ε
      let T := EpsChainB.firstStripV n c Λ uIn ε
      let DB := b0D uIn
      let Ω := paperLapse n Ωb
      let r := rb ∘ toUV n
      let φ := φb ∘ toUV n
      ∀ (D : Set (ℝ × ℝ)) (Ωε rε φε : ℝ × ℝ → ℝ),
        S ⊆ D → IsDoubleNullSolution 3 Λ D Ωε rε φε →
      let γ := Model2.renormLapse DB Ω r
      let γε := Model2.renormLapse D Ωε rε
      let V := fun p : ℝ × ℝ => |b0Vchart n p.2|
      let dv := chartVPartial (n : ℝ) (c^2) DB
      let dvε := chartVPartial (RrChainC.firstStripIndex c ε) (cε^2) D
      let ℓ := fun x : ℝ => 1 + Real.log (1 / x)
      let X := fun x : ℝ => x^(c^2 + 2)
      let Y := fun p => (V p)^(2 * (n : ℝ) - 1)
      let inv := fun z : ℝ × ℝ => (z.1, b0vOfV n z.2)
      let R := rε ∘ inv
      let Φ := φε ∘ inv
      let scaled := fun z => (1 - ε) * φb z
      let P := differenceV T n ε Φ scaled
      let Q := differenceU T Φ scaled
      let δm := fun p => Real.log (dvε rε p) - Real.log (dv r p)
      let uc := uCurve cε Λ
      let Θ := bondiRadial DB r (bondiRadial DB r φ)
      let Θε := bondiRadial D rε (bondiRadial D rε φε)
      let Δ₂ := fun p => Θε p - (1 - ε) * Θ p
      let kernel := fun (p : ℝ × ℝ) (t : ℝ) =>
        Real.sqrt (rε (t, p.2) / rε p) * (partialV D rε (t, p.2) / partialV D rε p)^2
      (∀ p ∈ S,
        let x := |p.1|
        let b := |uc p.2|
        let RII := (X x)^(-2 : ℝ) * b^(-(1/2 : ℝ)) * (V p)^((n : ℝ) - 1) *
          (x^(c^2 + 1) + x^(-(1/2 : ℝ)) * (V p)^((n : ℝ) - 1))
        x / B ≤ r p ∧ r p ≤ B * x ∧ x / B ≤ rε p ∧ rε p ≤ B * x ∧
        partialU D rε p ≤ 0 ∧ |partialU DB r p| ≤ B ∧
        0 < dv r p ∧ 0 < dvε rε p ∧
        (X x + Y p) / B ≤ dv r p ∧
        0 < γ p ∧ γ p ≤ B * x^(c^2) / (X x + Y p) ∧
        |partialU DB φ p| ≤ B * x^(-1 : ℝ) ∧
        |dv φ p| ≤ B * ((V p)^((n : ℝ) - 1) * x^(-(1/2 : ℝ)) + x^(c^2 + 1)) ∧
        |Θ p| ≤ B * (x^(-2 : ℝ) + x^(-(1/2 : ℝ)) * |p.2|^(-(3/2 : ℝ)) *
          min 1 ((Y p / X x)^2) + (if Y p < X x then RII else 0)) ∧
        |Real.log (γε p / γ p)| ≤ B * ε * ℓ x ∧
        |δm p| ≤ B * ε * ℓ x) →
      (∀ z ∈ T,
        let x := |z.1|
        |R z - rb z| ≤ B * θ⁻¹ * ε * x^(c^2 + 2 - θ) ∧
        |differenceU T R rb z| ≤ B * θ⁻¹ * ε * x^(2 - θ) ∧
        |Q z| ≤ B * θ⁻¹^2 * ε * x^((c^2 - 1) / 2 - 2 * θ) ∧
        |P z| ≤ B * θ⁻¹^2 * ε *
          (x^(c^2 + 1 - 2 * θ) + ℓ |z.2| * |z.2|^((n : ℝ) - 1) * x^(-(1/2 : ℝ)))) →
      (∀ p ∈ S,
        let b := uc p.2
        let x := |p.1|
        let Yv := Y p
        |Δ₂ (b, p.2)| ≤ B * ε * |b|^(-(c^4 + 5*c^2/2 + 3/2 + 4*(c^2+1)*θ)) ∧
        partialV D rε (b, p.2) / partialV D rε p ≤ B * Yv / (X x + Yv) ∧
        (∀ t ∈ Icc p.1 b,
          let z := (t, p.2)
          let s := |t|
          (partialV D rε z / partialV D rε p)^2 * |Λ| * γ z * r z ≤
            B * (X s + Yv) * X s / ((X x + Yv)^2 * s) ∧
          kernel p t ≤ B * Real.sqrt (s / x) * ((X s + Yv) / (X x + Yv))^2)) →
      ∀ p ∈ S,
        let x := |p.1|
        |Δ₂ p| ≤ C * ε *
          (x^(-2 - η) + V p * x^(-(25/4 : ℝ)))

end CriticalCollapse.Skel
