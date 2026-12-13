-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import CriticalCollapse.Data.FamilyRegularity
public import CriticalCollapse.Model.IsMaximalDevelopment
public import CriticalCollapse.Model.IsLocallyNaked
public import CriticalCollapse.Model.HasSpacelikeOnlySingularity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import CriticalCollapse.Internal.MainTheoremDoubleNullCentre

@[expose] public section

namespace CriticalCollapse

/-- **Theorem 1.1**, double-null quotient form (maximal classical `C³` developments of `C³` data, as
in `mainTheorem_doubleNull`), together with a property of the paper's construction of the same
family. The last conjunct is not part of the printed Theorem 1.1. It records that, for the `λ =
0` member `φ 0` of the very family asserted to exist, every maximal development carries along
its centre the Proposition 3.1 centre data `φ_Γ(u) = -c log(-u)` with `c² = (2n - 1)/(2n)`
(paper L.913–916, L.1236–1238, L.2858). In the centre-normalized gauge `Ω² = 1` on `Γ`
(L.808–818), so `-u` is the proper time `τ` remaining to the centre endpoint `b_Γ` and the
profile reads `-c log τ`. The conjunct constrains `φ 0` only through centre values of its
developments (`ψ` and `Ω²` on `Γ`, and the existence of `b_Γ`, L.919); it says nothing about the
data outside the past of `b_Γ`. It makes the dependence of the family on `n` part of the formal
statement (AR-02). -/
theorem mainTheorem_doubleNull_centre (Λ : ℝ) (hΛ : Λ < 0) (n : ℕ) (hn : 4 ≤ n) :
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
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact CriticalCollapse.Internal.mainTheorem_doubleNull_centre Λ hΛ n hn
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end CriticalCollapse
-- FROZEN_ANCHOR_SUFFIX_END
