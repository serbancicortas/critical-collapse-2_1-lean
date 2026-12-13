module

public import CriticalCollapse.Proofs.RrChainB.FirstStripConstructedContract
public import CriticalCollapse.Proofs.O2Chain.ChartConversion
public import CriticalCollapse.Proofs.EpsChainB.Bootstrap
public import CriticalCollapse.Proofs.BdBondi.Identities

@[expose] public section

namespace CriticalCollapse.Skel

open Set B0 B0x287 Elem Geom NCData O2Chain Rrx294

set_option autoImplicit false

/-- The six first-strip Bondi C² differences at paired physical points.
The C³ input is the Bondi conversion of the corrected outgoing-chart estimates. -/
def P_region_ii_epsilon_part_1_proposition_bondi_c2_differences : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (Λ : ℝ), Λ < 0 →
    let c := b0c n
    let α := alphaC c
    ∃ η₀ > 0, η₀ ≤ (2 - α) / 40 ∧
    ∀ η ∈ Ioc 0 η₀,
    let θ := η / (40 * (n : ℝ))
    ∀ B > 0, ∀ B₃ > 0, ∀ B_RI > 0,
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
      let γ := Gt36.bondiGamma DB Ω r
      let γε := Gt36.bondiGamma D Ωε rε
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
      let γbar := Gt36.bondiGammabar DB r
      let γbarε := Gt36.bondiGammabar D rε
      let Dr := BdBondi.radial DB r
      let Drε := BdBondi.radial D rε
      let N := partialU DB φ
      let Nε := partialU D φε
      let H₀ := fun v => ε * (2 - ε) * Real.log (2 * partialV DB r (uEps ε, v))
      let seam := RrChainC.firstStripPowerV c ε (uEps ε)
      let inversePower := RrChainB.outgoingPowerInverse (RrChainC.firstStripIndex c ε)
      let H := fun w => if seam < w then
        H₀ (inversePower w)
        else H₀ (inversePower seam)
      let Vhat := RrChainC.firstStripChart c Λ ε H true
      let Δ₂ := fun p => Drε (Drε φε) p - (1 - ε) * Dr (Dr φ) p
      (∀ p ∈ S,
        let x := |p.1|
        let y := V p
        x / B ≤ r p ∧ r p ≤ B * x ∧ x / B ≤ rε p ∧ rε p ≤ B * x ∧
        0 < dv r p ∧ 0 < dvε rε p ∧
        (X x + Y p) / B ≤ dv r p ∧
        0 < γ p ∧ γ p ≤ B * x^(-2 : ℝ) ∧
        |γbar p| ≤ B ∧ |γbarε p| ≤ B ∧ |N p| ≤ B * x^(-1 : ℝ) ∧
        |dv φ p| ≤ B * (y^((n : ℝ) - 1) * x^(-(1/2 : ℝ)) + x^(c^2 + 1)) ∧
        |Dr (Dr φ) p| ≤ B * (x^(-2 : ℝ) + y * x^(-(13/2 : ℝ))) ∧
        |Real.log (γε p / γ p)| ≤ B * ε * ℓ x ∧
        |δm p| ≤ B * ε * ℓ x) →
      (∀ z ∈ T,
        let x := |z.1|
        |R z - rb z| ≤ B * θ⁻¹ * ε * x^(c^2 + 2 - θ) ∧
        |differenceU T R rb z| ≤ B * θ⁻¹ * ε * x^(2 - θ) ∧
        |differenceV T n ε (partialU T R) (partialU T rb) z| ≤
          B * θ⁻¹ * ε * x^(c^2 + 1 - θ) ∧
        |Q z| ≤ B * θ⁻¹^2 * ε * x^((c^2 - 1) / 2 - 2 * θ) ∧
        |P z| ≤ B * θ⁻¹^2 * ε *
          (x^(c^2 + 1 - 2 * θ) + ℓ |z.2| * |z.2|^((n : ℝ) - 1) * x^(-(1/2 : ℝ)))) →
      (∀ p ∈ S,
        let x := |p.1|
        let W := |Vhat p.2|^(1 / 2 : ℝ) * x^(-20 : ℝ)
        ∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |(Drε^[j]) γε p| ≤ B₃ * (x^(-2 - (j : ℝ)) + W) ∧
          |(Drε^[j]) γbarε p| ≤ B₃ * (x^(-(j : ℝ)) + W) ∧
          |(Drε^[j]) φε p| ≤ B₃ * (x^(-(j : ℝ)) + W) ∧
          |(Drε^[j]) Nε p| ≤ B₃ * (x^(-1 - (j : ℝ)) + W)) →
      (∀ u ∈ Icc uIn (uEps ε),
        let p := (u, vCurve cε Λ u)
        let x := |u|
        let v := |p.2|
        let X := |u / p.2|
        let loss := 4 * θ
        (∀ i : ℕ, i ≤ 2 →
          |(Drε^[i]) γε p - (Dr^[i]) γ p| ≤
            B_RI * ε * v^(-(i : ℝ)) * X^(c^2 + loss)) ∧
        |γbarε p - γbar p| ≤ B_RI * ε * r p * x^(1 - loss) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 2 →
          |(Drε^[j]) γbarε p - (Dr^[j]) γbar p| ≤
            B_RI * ε * r p^(2 - j) * X^(c^2 + (j : ℝ) - 1 + loss) ∧
          |(Drε^[j]) φε p - (1 - ε) * (Dr^[j]) φ p| ≤
            B_RI * ε * r p * v^(1 - (j : ℝ)) * X^(c^2 + (1 / 2 : ℝ) + loss)) ∧
        |Nε p - (1 - ε) * N p| ≤ B_RI * ε * x^(1 + α / (2 * c^2) - α - loss) ∧
        |Drε Nε p - (1 - ε) * Dr N p| ≤ B_RI * ε * X^(c^2 + (1 / 2 : ℝ) + loss)) →
      (∀ p ∈ S, |Δ₂ p| ≤ B * ε * (|p.1|^(-2 - η) + V p * |p.1|^(-10 : ℝ))) →
      ∀ p ∈ S,
        let x := |p.1|
        let error := ε * V p * x^(-10 : ℝ)
        (∀ i : ℕ, i ≤ 2 →
          |(Drε^[i]) γε p - (Dr^[i]) γ p| ≤ C * (ε * x^(-2 - (i : ℝ) - η) + error)) ∧
        |γbarε p - γbar p| ≤ C * ε * x^(2 - η) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 2 →
          |(Drε^[j]) γbarε p - (Dr^[j]) γbar p| ≤ C * (ε * x^(-(j : ℝ) - η) + error)) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 2 →
          |(Drε^[j]) φε p - (1 - ε) * (Dr^[j]) φ p| ≤ C * (ε * x^(-(j : ℝ) - η) + error)) ∧
        |Nε p - (1 - ε) * N p| ≤ C * ε * x^(1 - α - η) ∧
        |Drε Nε p - (1 - ε) * Dr N p| ≤ C * (ε * x^(-2 - η) + error)

end CriticalCollapse.Skel
