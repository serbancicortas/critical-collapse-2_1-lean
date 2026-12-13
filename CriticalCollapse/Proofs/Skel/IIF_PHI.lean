module

public import CriticalCollapse.Proofs.O2Chain.ChartConversion
public import CriticalCollapse.Proofs.RrChainB.FirstStripConstructedContract
public import CriticalCollapse.Proofs.EpsChainB.Bootstrap

@[expose] public section

namespace CriticalCollapse.Skel

open Set B0 B0x287 Elem Geom NCData O2Chain

set_option autoImplicit false

/-- Canonical II-g with the refined logarithmic weight and both transport identities. -/
def IIF_PHI : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (Λ : ℝ), Λ < 0 →
    let c := b0c n
    let α := alphaC c
    ∃ η₀ > 0, η₀ ≤ (2 - α) / 40 ∧
    ∀ η ∈ Ioc (0 : ℝ) η₀,
    let θ := η / (40 * (n : ℝ))
    ∀ B > 0, ∀ C₀ > 0, ∀ Cb₁ > 0, ∀ Cr > 0,
    ∃ C > 0, ∃ U > 0, ∃ E > 0, E ≤ 1 / (200 * (n : ℝ)^2) ∧
    ∀ uIn ∈ Ico (-U) 0, ∀ V₀ > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog c)
        (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n) →
    ∀ ε ∈ Ioo (0 : ℝ) (min E (eps1 uIn)),
      let d := cEps c ε
      let S := RrChainC.firstStrip c Λ uIn ε
      let T := EpsChainB.firstStripV n c Λ uIn ε
      let D := b0D uIn
      let Ω := paperLapse n Ωb
      let r := rb ∘ toUV n
      let φ := φb ∘ toUV n
      ∀ (De : Set (ℝ × ℝ)) (Ωe re φe : ℝ × ℝ → ℝ),
        S ⊆ De → IsDoubleNullSolution 2 Λ De Ωe re φe →
      let γ := Model2.renormLapse D Ω r
      let γe := Model2.renormLapse De Ωe re
      let dv := chartVPartial n (c^2) D r
      let dve := chartVPartial (RrChainC.firstStripIndex c ε) (d^2) De re
      let ell := fun u : ℝ => 1 + Real.log (1 / |u|)
      let X := fun u : ℝ => |u|^(c^2 + 2)
      let Y := fun v : ℝ => |v|^(c^2)
      (∀ p ∈ S,
        0 < partialV D r p ∧ 0 < partialV De re p ∧
        |p.1| / 3 ≤ r p ∧ r p ≤ |p.1| ∧ |partialU D r p| ≤ 1 ∧
        γ p * dv p ≤ B * |p.1|^(c^2) ∧
        dv p ≤ B * (X p.1 + Y p.2) ∧ γ p ≤ B * |p.1|^(c^2) / (X p.1 + Y p.2) ∧
        |partialU D φ p| ≤ B * |p.1|^(-(1 : ℝ)) ∧
        |chartVPartial n (c^2) D φ p| ≤
          B * (|b0Vchart n p.2|^((n : ℝ) - 1) * |p.1|^(-(1 / 2 : ℝ)) + |p.1|^(c^2 + 1))) →
      (∀ p ∈ S,
        |Real.log (γe p / γ p)| ≤ (2 * C₀) * ε * ell p.1 ∧
        |Real.log (dve p) - Real.log (dv p)| ≤ (2 * C₀) * ε * ell p.1) →
      (∀ u ∈ Icc uIn (uEps ε),
        let p := (u, vCurve d Λ u)
        let δ₁ := 1 - α + (c^2 + 1) / 2
        |partialV D φ p| ≤ B * |u|^(-(1 / 2 : ℝ)) * |p.2|^(-(1 / 2 : ℝ)) ∧
        |partialU De φe p - (1 - ε) * partialU D φ p| ≤ B * ε * |u|^(δ₁ - 4 * θ) ∧
        |partialV De φe p - (1 - ε) * partialV D φ p| ≤ B * ε *
          (|u|^(c^2 + 1) * |p.2|^(-(c^2)) * |u / p.2|^θ + |u|^(δ₁ - 4 * θ))) →
      let inv := fun z : ℝ × ℝ => (z.1, b0vOfV n z.2)
      let R := re ∘ inv
      let Φ := φe ∘ inv
      let scaled := fun z => (1 - ε) * φb z
      let P := differenceV T n ε Φ scaled
      let Q := differenceU T Φ scaled
      (∀ z ∈ T,
        |R z - rb z| ≤ Cr * θ⁻¹ * ε * |z.1|^(c^2 + 2 - θ) ∧
        |differenceU T R rb z| ≤ Cr * θ⁻¹ * ε * |z.1|^(2 - θ)) →
      (∀ z ∈ T, EpsChainB.differenceEnergyV n c Λ uIn ε Φ φb z ≤
        (8 * Cb₁) * ε^2 * |z.1|^(α + c^2 - 1 - 4 * θ)) →
      ∀ z ∈ T,
        let μ := vEpsFactor n ε z.2
        let ellV := 1 + Real.log (1 / |z.2|)
        let A := partialU T R z / R z
        let Bε := μ * partialV T R z / R z
        let Bc := partialV T R z / R z
        let Ab := partialU T rb z / rb z
        let Bb := partialV T rb z / rb z
        let G := -(1 - ε) * ((A - Ab) * partialV T φb z + (Bε - Bb) * partialU T φb z)
        let H := -A * μ⁻¹ * P z - (1 - ε) *
          ((A * μ⁻¹ - Ab) * partialV T φb z + (Bc - Bb) * partialU T φb z)
        |Q z| ≤ C * θ⁻¹^2 * ε * |z.1|^((c^2 - 1) / 2 - 2 * θ) ∧
        |P z| ≤ C * θ⁻¹^2 * ε *
          (|z.1|^(c^2 + 1 - 2 * θ) + ellV * |z.2|^((n : ℝ) - 1) * |z.1|^(-(1 / 2 : ℝ))) ∧
        ellV ≤ C * η⁻¹ * |z.2|^(-η) ∧
        2 * partialU T P z + A * P z = -Bε * Q z + G ∧
        2 * partialV T Q z + Bc * Q z = H

end CriticalCollapse.Skel
