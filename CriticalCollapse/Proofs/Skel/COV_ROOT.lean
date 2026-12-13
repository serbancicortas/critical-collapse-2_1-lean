module

public import CriticalCollapse.Data.FamilyRegularity
public import CriticalCollapse.Model.IsMaximalDevelopment
public import CriticalCollapse.Model.IsLocallyNaked
public import CriticalCollapse.Model.HasSpacelikeOnlySingularity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import CriticalCollapse.Proofs.FrontierBP.Background

@[expose] public section

namespace CriticalCollapse.Skel

open Elem FrontierBP

set_option autoImplicit false

/-- Root realization on the standing B0 background with the fixed D6 cutoff:
the admissible cone and width thresholds are chosen after the background
coefficients and before the cone, the width and the fields (COVERING §0,
arXiv v1 L.2361). -/
def COV_ROOT : Prop :=
  ∀ (Λ : ℝ), Λ < 0 → ∀ (n : ℕ), 4 ≤ n →
    ∀ κ CE CI : ℝ,
    ∃ U ∈ Set.Ioo (0 : ℝ) 1, ∃ W > 0,
    ∀ uIn₀ ∈ Set.Ico (-U) 0, ∀ V₀ ∈ Set.Ioc (0 : ℝ) W,
    ∀ Ωbg rbg φbg : ℝ × ℝ → ℝ,
    IsB0Background n Λ κ CE CI uIn₀ V₀ Ωbg rbg φbg →
    let κ₁ := min 1 (κ / (2 * CE)) * (4 : ℝ)^(-(b0c n ^ 2 + 2))
    let V₆ := V₀
    let VSharp := min (κ₁ * V₀ / 2) V₆
    let VFlat := VSharp / 2
    ∃ r₀ > 0, r₀ = rbg (uIn₀, VFlat) ∧
      ∀ rIn ∈ Set.Ioo 0 r₀, ∃ ε > 0, ∃ φ : ℝ → ℝ → ℝ,
        DataFamilyRegularity ε rIn φ ∧
        (∀ lam ∈ Set.Ioo (-ε) ε, ∃ (D : Set (ℝ × ℝ)) (Ω2 r ψ : ℝ × ℝ → ℝ),
            IsMaximalDevelopment 3 Λ rIn (φ lam) D Ω2 r ψ) ∧
        (∀ (D : Set (ℝ × ℝ)) (Ω2 r ψ : ℝ × ℝ → ℝ),
            IsMaximalDevelopment 3 Λ rIn (φ 0) D Ω2 r ψ → IsLocallyNaked rIn D r) ∧
        (∀ lam ∈ Set.Ioo (-ε) 0, ∀ (D : Set (ℝ × ℝ)) (Ω2 r ψ : ℝ × ℝ → ℝ),
            IsMaximalDevelopment 3 Λ rIn (φ lam) D Ω2 r ψ → ¬ FormsSingularity rIn D) ∧
        (∀ lam ∈ Set.Ioo 0 ε, ∀ (D : Set (ℝ × ℝ)) (Ω2 r ψ : ℝ × ℝ → ℝ),
            IsMaximalDevelopment 3 Λ rIn (φ lam) D Ω2 r ψ →
              HasTrappedCircle D r ∧ HasSpacelikeOnlySingularity rIn D r) ∧
        (∀ (D : Set (ℝ × ℝ)) (Ω2 r ψ : ℝ × ℝ → ℝ),
            IsMaximalDevelopment 3 Λ rIn (φ 0) D Ω2 r ψ →
              ∃ b ∈ centerEndpoint D, ∀ s : ℝ, (s, s) ∈ D →
                ψ (s, s) = -Real.sqrt ((2 * n - 1) / (2 * n)) *
                  Real.log (∫ σ in s..b.1, Real.sqrt (Ω2 (σ, σ))))

end CriticalCollapse.Skel
