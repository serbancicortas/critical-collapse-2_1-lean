module

public import CriticalCollapse.Proofs.O2Chain.ChartConversion
public import CriticalCollapse.Proofs.RrChainB.FirstStripConstructedContract
public import CriticalCollapse.Proofs.EpsChainB.Bootstrap

@[expose] public section

namespace CriticalCollapse.Skel

open Set B0 B0x287 Elem Geom NCData O2Chain

set_option autoImplicit false

/-- Global first-strip closure on each development attaining the prescribed data. -/
def O2_BOOT : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (Λ : ℝ), Λ < 0 →
    let c := b0c n
    let α := alphaC c
    ∃ η₀ > 0, η₀ ≤ (2 - α) / 40 ∧
    ∀ η ∈ Ioc (0 : ℝ) η₀,
    ∃ C₀ > 0, ∃ Cb₁ > 0, ∃ Cb₂ > 0,
    let M₃ := 2 * C₀
    let M₄ := 2 * C₀
    let M₁ := 8 * Cb₁
    let M₂ := 4 * Cb₂
    ∃ U > 0, ∃ E > 0, E ≤ 1 / (200 * (n : ℝ)^2) ∧
    ∀ uIn ∈ Ico (-U) 0, ∀ V₀ > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog c)
        (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n) →
    ∀ ε ∈ Ioo (0 : ℝ) (min E (eps1 uIn)),
      let d := cEps c ε
      let S := RrChainC.firstStrip c Λ uIn ε
      let D := b0D uIn
      let Ω := paperLapse n Ωb
      let r := rb ∘ toUV n
      ∀ (De : Set (ℝ × ℝ)) (Ωe re φe : ℝ × ℝ → ℝ),
        let I := NCData.regionIEps uIn (uEps ε) c Λ ε
        S ⊆ De → I ⊆ De → IsDoubleNullSolution 3 Λ De Ωe re φe →
        HasCenterData I (phiCenterLog d) Ωe re φe →
        (∀ v, (uEps ε,v) ∈ I → re (uEps ε,v) = r (uEps ε,v) ∧
          φe (uEps ε,v) = (1-ε)*φb (toUV n (uEps ε,v))) →
      let γ := Model2.renormLapse D Ω r
      let γe := Model2.renormLapse De Ωe re
      let dv := chartVPartial n (c^2) D r
      let dve := chartVPartial (RrChainC.firstStripIndex c ε) (d^2) De re
      let Φ := fun p : ℝ × ℝ => φe (p.1, b0vOfV n p.2)
      let E₁ := EpsChainB.differenceEnergyV n c Λ uIn ε Φ φb
      let E₂ := EpsChainB.differenceEnergyU n c Λ uIn ε Φ φb
      let β₁ := α + c^2 - 1 - 2 * η
      let β₂ := (5 * (n : ℝ) - 1) / (4 * (n : ℝ)^2) - 2 * η
      let ell := fun u : ℝ => 1 + Real.log (1 / |u|)
      let L₃ := fun p => |Real.log (γe p / γ p)|
      let L₄ := fun p => |Real.log (dve p) - Real.log (dv p)|
      let bootstrap := fun p : ℝ × ℝ =>
        E₁ (toUV n p) ≤ M₁ * ε^2 * |p.1|^β₁ ∧
        E₂ (toUV n p) ≤ M₂ * ε^2 * |p.1|^β₂ ∧
        L₃ p ≤ M₃ * ε * ell p.1 ∧ L₄ p ≤ M₄ * ε * ell p.1
      ∀ p ∈ S, bootstrap p

end CriticalCollapse.Skel
