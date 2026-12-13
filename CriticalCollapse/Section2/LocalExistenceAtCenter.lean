-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import CriticalCollapse.Model.IsDoubleNullSolution
public import CriticalCollapse.Section2.CenterTriangle
public import CriticalCollapse.Section2.HasCenterData
import CriticalCollapse.Internal.LocalExistenceAtCenter

@[expose] public section

namespace CriticalCollapse

open Filter Topology
open scoped ContDiff

/-- **Proposition 2.1** (local existence at the centre). Let `φΓ` be smooth in a neighbourhood of
`u_in`. For `v₀ - u_in > 0` sufficiently small, there is a unique smooth solution of the
double-null system with initial data at the centre given by `φΓ`, defined in
`D_{u_in, v₀} = {u_in ≤ u ≤ v ≤ v₀}`. -/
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
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact CriticalCollapse.Internal.localExistenceAtCenter Λ hΛ uIn φΓ hφΓ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end CriticalCollapse
-- FROZEN_ANCHOR_SUFFIX_END
