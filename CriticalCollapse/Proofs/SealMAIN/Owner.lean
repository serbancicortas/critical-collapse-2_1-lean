module

public import CriticalCollapse.Data.FamilyRegularity
public import CriticalCollapse.Model.IsMaximalDevelopment
public import CriticalCollapse.Model.IsLocallyNaked
public import CriticalCollapse.Model.HasSpacelikeOnlySingularity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import CriticalCollapse.Proofs.CondA_mainTheorem.Main
import CriticalCollapse.Proofs.FrontierSEG13.Main

@[expose] public section

namespace CriticalCollapse.SealMAIN

theorem mainTheorem_doubleNull_centre_proof (Λ : ℝ) (hΛ : Λ < 0) (n : ℕ) (hn : 4 ≤ n) :
    ∃ r₀ > 0, ∀ rIn ∈ Set.Ioo 0 r₀, ∃ ε > 0, ∃ φ : ℝ → ℝ → ℝ,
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
                Real.log (∫ σ in s..b.1, Real.sqrt (Ω2 (σ, σ)))) :=
  by exact CriticalCollapse.Cond.A_mainTheorem_of_skel CriticalCollapse.FrontierSEG13.covRoot Λ hΛ n hn

end CriticalCollapse.SealMAIN
