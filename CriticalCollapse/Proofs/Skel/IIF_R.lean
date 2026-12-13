module

public import CriticalCollapse.Proofs.O2Chain.ChartConversion
public import CriticalCollapse.Proofs.RrChainB.FirstStripConstructedContract
public import CriticalCollapse.Proofs.EpsChainB.Bootstrap

@[expose] public section

namespace CriticalCollapse.Skel

open Set B0 B0x287 Elem Geom NCData O2Chain

set_option autoImplicit false

/-- Canonical II-f, including the matched mixed-radius identity. -/
def IIF_R : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (Λ : ℝ), Λ < 0 →
    let c := b0c n
    let α := alphaC c
    ∃ η₀ > 0, η₀ ≤ (2 - α) / 40 ∧
    ∀ η ∈ Ioc (0 : ℝ) η₀,
    let θ := η / (40 * (n : ℝ))
    ∀ C₀ > 0,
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
        S ⊆ De → regionIEps uIn (uEps ε) c Λ ε ⊆ De →
        IsDoubleNullSolution 3 Λ De Ωe re φe →
        HasCenterData (regionIEps uIn (uEps ε) c Λ ε) (phiCenterLog d) Ωe re φe →
        (∀ v, (uEps ε,v) ∈ regionIEps uIn (uEps ε) c Λ ε →
          re (uEps ε,v) = r (uEps ε,v) ∧ φe (uEps ε,v) = (1-ε)*φ (uEps ε,v)) →
      let γ := Model2.renormLapse D Ω r
      let γe := Model2.renormLapse De Ωe re
      let dv := chartVPartial n (c^2) D r
      let dve := chartVPartial (RrChainC.firstStripIndex c ε) (d^2) De re
      let ell := fun u : ℝ => 1 + Real.log (1 / |u|)
      (∀ p ∈ S,
        |Real.log (γe p / γ p)| ≤ (2 * C₀) * ε * ell p.1 ∧
        |Real.log (dve p) - Real.log (dv p)| ≤ (2 * C₀) * ε * ell p.1) →
      let inv := fun z : ℝ × ℝ => (z.1, b0vOfV n z.2)
      let R := re ∘ inv
      let δr := fun z => R z - rb z
      ∀ z ∈ T,
        let p := inv z
        let a := γe p / γ p - 1
        let δm' := Real.log (dve p) - Real.log (dv p)
        let mixed := differenceV T n ε (partialU T R) (partialU T rb) z
        |δr z| ≤ C * θ⁻¹ * ε * |z.1|^(c^2 + 2 - θ) ∧
        |differenceU T R rb z| = |partialU T δr z| ∧
        |differenceU T R rb z| ≤ C * θ⁻¹ * ε * |z.1|^(2 - θ) ∧
        |mixed| ≤ C * θ⁻¹ * ε * |z.1|^(c^2 + 1 - θ) ∧
        mixed = (Λ / 2) * γ p * r p * dv p *
          ((1 + a) * (1 + δr z / r p) * Real.exp δm' - 1)

end CriticalCollapse.Skel
