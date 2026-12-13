-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import CriticalCollapse.Model.IsMaximalDevelopment
import CriticalCollapse.Internal.MassGapFiniteCone

@[expose] public section

namespace CriticalCollapse

/-- **Mass gap** (paper Theorem 1.3, citing WCC2 Theorem 1.2), the `k = 2` classical specialization
used in Proposition 6.1. Let `(D, Ω², r, φ)` be a maximal classical `C²` development (paper
Definition 2.3 with `k = 2`: `Ω² ∈ C²`, `r ∈ C³`, `φ ∈ C²`) of `C³` characteristic data `φd` on
the finite cone `{u = 0, 0 ≤ r ≤ r_in}`. (`C³` data on a finite cone satisfy WCC2's `k = 2`
partial-data conditions (WCC2 Def. A.1), whose scalar condition is weighted `H³`; the classical
statement is justified from the WCC2 argument.) If the Hawking mass at the cone point `v = v₀`
(`0 < v₀ ≤ 2 r_in`) satisfies `m < 1`, then the development is regular in the domain of
dependence of the subcone `{v ≤ v₀}`: it contains `{(u, v) : 0 ≤ u ≤ v ≤ v₀}`. The endpoint `v₀
= 2 r_in` is the paper's L.585 form. The printed "for any `k ≥ 2`" is tracked separately;
classical `C³` regularity is the separate statement `classicalContinuation`. -/
theorem massGap_finiteCone (Λ : ℝ) (hΛ : Λ < 0) (rIn : ℝ) (φd : ℝ → ℝ)
    (hφd : ContDiffOn ℝ 3 φd (Set.Icc 0 rIn))
    (D : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ) (hD : IsMaximalDevelopment 2 Λ rIn φd D Ω2 r φ)
    (v₀ : ℝ) (hv₀ : v₀ ∈ Set.Ioc 0 (2 * rIn)) (hm : hawkingMass Λ D Ω2 r (0, v₀) < 1) :
    {p ∈ domainOfDependence rIn | p.2 ≤ v₀} ⊆ D :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact CriticalCollapse.Internal.massGap_finiteCone Λ hΛ rIn φd hφd D Ω2 r φ hD v₀ hv₀ hm
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end CriticalCollapse
-- FROZEN_ANCHOR_SUFFIX_END
