module

public import CriticalCollapse.Proofs.O2Chain.ChartConversion
public import CriticalCollapse.Proofs.RrChainB.FirstStripConstructedContract
public import CriticalCollapse.Proofs.EpsChainB.Bootstrap

@[expose] public section

namespace CriticalCollapse.Skel

open Set B0 B0x287 Elem Geom NCData O2Chain

set_option autoImplicit false

/-- The first-strip rerun supplying the weak A3w and A4w estimates. -/
def RR_64_C2w : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (Λ : ℝ), Λ < 0 →
    let c := b0c n
    let α := alphaC c
    ∃ η₀ > 0, η₀ ≤ (2 - α) / 40 ∧
    ∀ η ∈ Ioc (0 : ℝ) η₀,
    let θ := η / (40 * (n : ℝ))
    ∀ B > 0, ∀ Cb₁ > 0, ∀ Cb₂ > 0, ∀ Cw > 0,
    ∃ C > 0, ∃ U > 0, ∃ E > 0, E ≤ 1 / (200 * (n : ℝ)^2) ∧
    ∀ uIn ∈ Ico (-U) 0, ∀ V₀ > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog c)
        (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n) →
    ∀ ε ∈ Ioo (0 : ℝ) (min E (eps1 uIn)),
      let d := cEps c ε
      let m := RrChainC.firstStripIndex c ε
      let S := RrChainC.firstStrip c Λ uIn ε
      let D := b0D uIn
      let Ω := paperLapse n Ωb
      let r := rb ∘ toUV n
      ∀ (De : Set (ℝ × ℝ)) (Ωe re φe : ℝ × ℝ → ℝ),
        S ⊆ De → IsDoubleNullSolution 2 Λ De Ωe re φe →
      let γ := Model2.renormLapse D Ω r
      let γe := Model2.renormLapse De Ωe re
      let dv := chartVPartial n (c^2) D r
      let dve := chartVPartial m (d^2) De re
      let Φ := fun p : ℝ × ℝ => φe (p.1, b0vOfV n p.2)
      let X := fun u : ℝ => |u|^(c^2 + 2)
      let Y := fun v : ℝ => |v|^(c^2)
      let lapseWeight := fun p : ℝ × ℝ => |p.2 / p.1|^(c^2) + |p.1|^2
      (∀ p ∈ S,
        let Vε := RrChainC.firstStripPowerV c ε p.2
        let size := |p.1|^(d^2 + 2) + |Vε|^(2 * m - 1)
        |re p - |p.1| / 2| ≤ B * |p.1|^(d^2 + 2) ∧
        |partialU De re p + 1 / 2| ≤ B * |p.1|^2 ∧
        dve p ∈ Icc (B⁻¹ * size) (B * size)) →
      (∀ p ∈ S,
        EpsChainB.differenceEnergyV n c Λ uIn ε Φ φb (toUV n p) ≤
          (8 * Cb₁) * ε^2 * |p.1|^(α + c^2 - 1 - 4 * θ) ∧
        EpsChainB.differenceEnergyU n c Λ uIn ε Φ φb (toUV n p) ≤
          (4 * Cb₂) * ε^2 * |p.1|^((5 * (n : ℝ) - 1) / (4 * (n : ℝ)^2) - 4 * θ)) →
      (∀ p ∈ S,
        let uStar := min |p.1| (|p.2|^(c^2 / (c^2 + 2)))
        |(γe p)⁻¹ - (γ p)⁻¹| ≤ Cw * θ⁻¹ * ε * |p.1|^(-θ) * lapseWeight p ∧
        |chartVPartial n (c^2) De re p - dv p| ≤
          Cw * θ⁻¹ * ε * (X p.1 + Y p.2) *
            min (|p.2|^(-θ)) (uStar^(-θ * (c^2 + 2) / c^2))) →
      ∀ p ∈ S,
        |(γe p)⁻¹ - (γ p)⁻¹| ≤ C * θ⁻¹ * ε * |p.1|^(-θ) * lapseWeight p ∧
        |chartVPartial n (c^2) De re p - dv p| ≤
          C * θ⁻¹ * ε * (X p.1 + Y p.2) * |p.2|^(-θ)

end CriticalCollapse.Skel
