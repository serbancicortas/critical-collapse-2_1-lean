module

public import CriticalCollapse.Model.IsDoubleNullSolution
public import CriticalCollapse.Section2.CenterTriangle
public import CriticalCollapse.Section2.HasCenterData
public import CriticalCollapse.Proofs.LocexFrozen208.Final

/-!
# Provider for `CriticalCollapse.localExistenceAtCenter`

This module restates the frozen statement verbatim and proves it using
`CriticalCollapse.LocexFrozen208.localExistenceAtCenter_proof`.
Keep this module independent of the frozen anchor `CriticalCollapse.Section2.LocalExistenceAtCenter`.
-/

public section

namespace CriticalCollapse.Internal

open Filter Topology
open scoped ContDiff

theorem localExistenceAtCenter (Λ : ℝ) (hΛ : Λ < 0) (uIn : ℝ) (φΓ : ℝ → ℝ)
    (hφΓ : ∃ U ∈ 𝓝 uIn, ContDiffOn ℝ ∞ φΓ U) :
    ∃ δ > 0, ∀ v₀ ∈ Set.Ioo uIn (uIn + δ),
      ∃ Ω2 r φ : ℝ × ℝ → ℝ,
        (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ (centerTriangle uIn v₀) Ω2 r φ) ∧
        HasCenterData (centerTriangle uIn v₀) φΓ Ω2 r φ ∧
        ∀ Ω2' r' φ' : ℝ × ℝ → ℝ,
          (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ (centerTriangle uIn v₀) Ω2' r' φ') →
          HasCenterData (centerTriangle uIn v₀) φΓ Ω2' r' φ' →
            Set.EqOn Ω2' Ω2 (centerTriangle uIn v₀) ∧ Set.EqOn r' r (centerTriangle uIn v₀) ∧
              Set.EqOn φ' φ (centerTriangle uIn v₀) :=
  CriticalCollapse.LocexFrozen208.localExistenceAtCenter_proof Λ hΛ uIn φΓ hφΓ

end CriticalCollapse.Internal

end
