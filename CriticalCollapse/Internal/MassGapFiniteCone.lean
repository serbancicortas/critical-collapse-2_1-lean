module

public import CriticalCollapse.Model.IsMaximalDevelopment
public import CriticalCollapse.Proofs.SealMG.Main

/-!
# Provider for `CriticalCollapse.massGap_finiteCone`

This module restates the frozen statement verbatim and proves it using
the theorem `CriticalCollapse.SealMG.massGap_finiteCone_proof`
(`CriticalCollapse/Proofs/SealMG/Main.lean`).
It must not import the frozen anchor `CriticalCollapse.WCC2.MassGapFiniteCone`.
-/

public section

namespace CriticalCollapse.Internal

theorem massGap_finiteCone (Λ : ℝ) (hΛ : Λ < 0) (rIn : ℝ) (φd : ℝ → ℝ)
    (hφd : ContDiffOn ℝ 3 φd (Set.Icc 0 rIn))
    (D : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ) (hD : IsMaximalDevelopment 2 Λ rIn φd D Ω2 r φ)
    (v₀ : ℝ) (hv₀ : v₀ ∈ Set.Ioc 0 (2 * rIn)) (hm : hawkingMass Λ D Ω2 r (0, v₀) < 1) :
    {p ∈ domainOfDependence rIn | p.2 ≤ v₀} ⊆ D :=
  by exact CriticalCollapse.SealMG.massGap_finiteCone_proof Λ hΛ rIn φd hφd D Ω2 r φ hD v₀ hv₀ hm

end CriticalCollapse.Internal

end
