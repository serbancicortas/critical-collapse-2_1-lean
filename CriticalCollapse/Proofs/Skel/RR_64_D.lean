module

public import CriticalCollapse.Proofs.RiiEps.BackgroundClosed
public import CriticalCollapse.Proofs.RrChainB.FirstStripConstructedContract
public import CriticalCollapse.Proofs.EpsChainB.Bootstrap
public import CriticalCollapse.Proofs.O2Chain.BondiTransport
public import CriticalCollapse.Proofs.BdBondi.Identities
public import CriticalCollapse.Proofs.BondiConv2.Formulas

@[expose] public section

namespace CriticalCollapse.Skel

open Set B0 B0x287 Elem Geom NCData O2Chain

set_option autoImplicit false

/-- First-strip C¹, paired Bondi C², and equal-radius incoming-cone differences. -/
def RR_64_D : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (Λ : ℝ), Λ < 0 →
    let c := b0c n
    let α := alphaC c
    ∃ η₀ > 0, η₀ ≤ (2 - α) / 40 ∧
    ∀ η ∈ Ioc 0 η₀,
      let θ := η / (40 * (n : ℝ))
      ∀ C_R > 0, ∀ C_φ > 0, ∀ C_γ > 0, ∀ C_D₂ > 0, ∀ C_BD > 0,
      ∃ U > 0, U ≤ 1 ∧ ∃ C > 0,
      ∀ εP1 > (0 : ℝ), ∀ εP4 > (0 : ℝ), ∀ ε₅ > (0 : ℝ),
      let εRR := min (1 / (200 * (n : ℝ)^2)) (min εP1 (min εP4 ε₅))
      ∀ uIn ∈ Ico (-U) 0, ∀ V₀ > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      let P₀ := b0P n uIn V₀
      let DB := b0D uIn
      let Ω := paperLapse n Ωb
      let r := rb ∘ toUV n
      let φ := φb ∘ toUV n
      IsDoubleNullSolution 3 Λ P₀ Ωb rb φb →
      HasCenterData DB (phiCenterLog c) Ω r φ →
      let J := Icc 0 (rb (uIn, V₀))
      let f := RiiEps.backgroundConeData n uIn V₀ rb φb
      let r₀ := rb (uIn, 0)
      let matchingJets :=
        ∀ i : ℕ, i ≤ 3 →
          iteratedDerivWithin i f (Icc 0 r₀) r₀ = iteratedDerivWithin i f J r₀ ∧
          iteratedDerivWithin i f (Icc r₀ (rb (uIn, V₀))) r₀ = iteratedDerivWithin i f J r₀
      ∀ C_bg > 0, ∀ C_in > 0,
      (ContDiffOn ℝ 3 f J ∧
        (∀ i : ℕ, i ≤ 3 → ∀ ρ ∈ J, |iteratedDerivWithin i f J ρ| ≤ C_bg) ∧ matchingJets) →
      ∀ εGeom > (0 : ℝ), ∀ εIn > (0 : ℝ), ∀ εSuppliers > (0 : ℝ),
      ∀ ε ∈ Ioo 0 (min εRR (min (eps1 uIn) (min εGeom (min εIn εSuppliers)))),
        let cε := cEps c ε
        let S := RrChainC.firstStrip c Λ uIn ε
        let T := EpsChainB.firstStripV n c Λ uIn ε
        let inv := fun z : ℝ × ℝ => (z.1, b0vOfV n z.2)
        ∀ (D : Set (ℝ × ℝ)) (Ωε rε φε : ℝ × ℝ → ℝ),
        S ⊆ D → IsDoubleNullSolution 3 Λ D Ωε rε φε →
        let R := rε ∘ inv
        let Φ := φε ∘ inv
        let scaled := fun z => (1 - ε) * φb z
        let γ := Gt36.bondiGamma DB Ω r
        let γε := Gt36.bondiGamma D Ωε rε
        let γbar := Gt36.bondiGammabar DB r
        let γbarε := Gt36.bondiGammabar D rε
        let Dr := BdBondi.radial DB r
        let Drε := BdBondi.radial D rε
        let N := partialU DB φ
        let Nε := partialU D φε
        let ΔuR := differenceU T R rb
        let ΔVuR := differenceV T n ε (partialU T R) (partialU T rb)
        let Q := differenceU T Φ scaled
        let P := differenceV T n ε Φ scaled
        let Δγ := differenceV T n ε (γε ∘ inv) (γ ∘ inv)
        let γWeight := fun z : ℝ × ℝ =>
          |z.1|^(c^2 - 1 - η) + |z.2|^(2 * (n : ℝ) - 2 - η) * |z.1|^(-c^2 - 4)
        let W := fun p : ℝ × ℝ => |b0Vchart n p.2| * |p.1|^(-10 : ℝ)
        let Δ₂ := fun p => Drε (Drε φε) p - (1 - ε) * Dr (Dr φ) p
        (∀ z ∈ T,
          let x := |z.1|
          |R z - rb z| ≤ C_R * θ⁻¹ * ε * x^(c^2 + 2 - θ) ∧
          |ΔuR z| ≤ C_R * θ⁻¹ * ε * x^(2 - θ) ∧
          |ΔVuR z| ≤ C_R * θ⁻¹ * ε * x^(c^2 + 1 - θ)) →
        (∀ z ∈ T,
          let x := |z.1|
          let y := |z.2|
          |Q z| ≤ C_φ * θ⁻¹^2 * ε * x^((c^2 - 1) / 2 - 2 * θ) ∧
          |P z| ≤ C_φ * θ⁻¹^2 * ε *
            (x^(c^2 + 1 - 2 * θ) + (1 + Real.log (1 / y)) *
              y^((n : ℝ) - 1) * x^(-(1 / 2 : ℝ)))) →
        (∀ z ∈ T, |Δγ z| ≤ C_γ * ε * γWeight z) →
        (∀ p ∈ S,
          let K := fun t : ℝ => Real.sqrt (rε (t, p.2) / rε p) *
            (partialV D rε (t, p.2) / partialV D rε p)^2
          (∀ t ∈ Icc p.1 (uCurve cε Λ p.2), K t ∈ Icc 0 1) ∧
          |Δ₂ p| ≤ C_D₂ * ε * (|p.1|^(-2 - η) + W p)) →
        let bondiRows := fun (B : ℝ) (p : ℝ × ℝ) =>
          let x := |p.1|
          (∀ i : ℕ, i ≤ 2 →
            |(Drε^[i]) γε p - (Dr^[i]) γ p| ≤ B * (ε * x^(-2 - (i : ℝ) - η) + ε * W p)) ∧
          |γbarε p - γbar p| ≤ B * ε * x^(2 - η) ∧
          (∀ j : ℕ, 1 ≤ j → j ≤ 2 →
            |(Drε^[j]) γbarε p - (Dr^[j]) γbar p| ≤ B * (ε * x^(-(j : ℝ) - η) + ε * W p)) ∧
          (∀ j : ℕ, 1 ≤ j → j ≤ 2 →
            |(Drε^[j]) φε p - (1 - ε) * (Dr^[j]) φ p| ≤
              B * (ε * x^(-(j : ℝ) - η) + ε * W p)) ∧
          |Nε p - (1 - ε) * N p| ≤ B * ε * x^(1 - α - η) ∧
          |Drε Nε p - (1 - ε) * Dr N p| ≤ B * (ε * x^(-2 - η) + ε * W p)
        (∀ p ∈ S, bondiRows C_BD p) →
        let chart := Gt36.bondiMap rε
        let Jε := BondiConv2.fixedUSlice (chart '' S) uIn
        let fε := fun ρ => φε (Function.invFunOn chart S (uIn, ρ))
        (Jε ⊆ J ∧ ∀ ρ ∈ Jε, ∀ i : ℕ, i ≤ 2 →
          |iteratedDerivWithin i fε Jε ρ - iteratedDerivWithin i f J ρ| ≤ C_in * ε) →
        (∀ z ∈ T,
          let x := |z.1|
          let y := |z.2|
          |R z - rb z| ≤ C * ε * x^(c^2 + 2 - η) ∧
          |ΔuR z| ≤ C * ε * x^(2 - η) ∧
          |ΔVuR z| ≤ C * ε *
            (x^(c^2 + 1 - η) + y^(2 * (n : ℝ) - 1 - η) * x^(-1 : ℝ)) ∧
          |Q z| ≤ C * ε * x^(1 - α - η) ∧
          |P z| ≤ C * ε * (x^(c^2 + 1 - η) + y^((n : ℝ) - 1 - η) * x^(-(1 / 2 : ℝ))) ∧
          |Δγ z| ≤ C * ε * γWeight z) ∧
        (∀ p ∈ S, bondiRows C p) ∧
        ContDiffOn ℝ 3 f J ∧
        (∀ i : ℕ, i ≤ 3 → ∀ ρ ∈ J, |iteratedDerivWithin i f J ρ| ≤ C_bg) ∧
        matchingJets ∧ Jε ⊆ J ∧
        ∀ ρ ∈ Jε, ∀ i : ℕ, i ≤ 2 →
          |iteratedDerivWithin i fε Jε ρ - iteratedDerivWithin i f J ρ| ≤ C_in * ε

end CriticalCollapse.Skel
