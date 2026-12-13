module

public import CriticalCollapse.Proofs.RrChainB.FirstStripConstructedContract
public import CriticalCollapse.Proofs.O2Chain.PrintedSources
public import CriticalCollapse.Proofs.MiscBGA.BackgroundIntegrals

@[expose] public section

namespace CriticalCollapse.Skel

open Set MeasureTheory B0 B0x287 Elem NCData Ri211 O2Chain

set_option autoImplicit false

/-- Uniform background J and Q bounds with the perturbed matching curve as base. -/
def BG_CEPS_JQ : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (Λ : ℝ), Λ < 0 →
    let c := b0c n
    let α := alphaC c
    let Kwide := (4 : ℝ)^(zC c - 1) * |Λ|^(1 / c^2)
    ∃ U > 0, U ≤ 1 ∧ U ≤ Kwide^(-1 / (c^2 + 1)) ∧
    ∃ epsP4 > 0, epsP4 ≤ 1 / (16 * (1 + abs (Real.log |Λ| / Real.log 4))) ∧
    ∃ C > 0,
    (n : ℝ)⁻¹ ≤ 2 - α ∧
    ∀ uIn ∈ Ico (-U) 0, ∀ V₀ > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb →
      let D := b0D uIn
      let Ω := paperLapse n Ωb
      let r := rb ∘ toUV n
      let φ := φb ∘ toUV n
      let wide := regionK (c^2) Kwide uIn
      HasCenterData D (phiCenterLog c) Ω r φ →
      IsDoubleNullSolution 3 Λ wide Ω r φ →
    ∀ ε ∈ Ioc (0 : ℝ) (min epsP4 (1 / 20)),
      uEps ε ∈ Ico uIn 0 →
      let cε := cEps c ε
      let γ := Model2.renormLapse D Ω r
      let q := fun s => (|Λ| / 4) * |s| * γ (s, vCurve cε Λ s)
      (∀ s ∈ Icc uIn (uEps ε), (s, vCurve cε Λ s) ∈ wide) →
      (∀ s ∈ Icc uIn (uEps ε),
        let v := vCurve cε Λ s
        abs (partialV D (fun p => Real.log (γ p)) (s, v) - c^2 / |v|) ≤
          C * |s|^(2 - α) / |v| ∧
        |boundaryJ2 D Ω r c cε Λ s| ≤ 3 * C * |s|^(1 - α)) ∧
      ∀ p ∈ RrChainC.firstStrip c Λ uIn ε,
        let u := p.1
        let v := p.2
        let b := uCurve cε Λ v
        let J₁ := fun s => printedJ1 D Ω r cε Λ (s, v)
        let J₂ := boundaryJ2 D Ω r c cε Λ
        let J₃ := fun s => printedJ3 D Ω φ cε Λ (s, v)
        let Q := ∫ s in u..b, q s
        (∫ s in u..b, |J₁ s|) ≤ C * |u|^(2 - α) ∧
        (∫ s in u..b, |J₂ s|) ≤ 3 * C * |u|^(2 - α) / (2 - α) ∧
        (∫ s in u..b, |J₃ s|) ≤ C * |u|^(2 - α) ∧
        0 ≤ Q ∧ |printedJ D Ω r φ c cε Λ u v| + |Q| ≤ C * |u|^(2 - α)

end CriticalCollapse.Skel
