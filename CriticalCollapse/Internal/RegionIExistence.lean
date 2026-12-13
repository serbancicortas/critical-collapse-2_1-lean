module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import CriticalCollapse.Model.IsDoubleNullSolution
public import CriticalCollapse.Section2.HasCenterData
public import CriticalCollapse.Section3.RegionI
public import CriticalCollapse.Section3.PhiCenterLog
public import CriticalCollapse.Section3.GarfinklePhi
public import CriticalCollapse.Section3.GarfinkleOmega2
public import CriticalCollapse.Proofs.Ria279.OwnerSeven

/-!
# Provider for `CriticalCollapse.regionIExistence`

This module restates the frozen statement verbatim and proves it using
`CriticalCollapse.Ria279.mainPropositionRegionI`.
Keep this module independent of the frozen anchor `CriticalCollapse.Section3.RegionIExistence`.
-/

public section

namespace CriticalCollapse.Internal

open Filter Topology

theorem regionIExistence (Λ : ℝ) (hΛ : Λ < 0) (c : ℝ) (hc₁ : 3 / 4 ≤ c ^ 2)
    (hc₂ : c ^ 2 < 1) :
    ∃ U > 0, ∃ C > 0, ∀ uIn ∈ Set.Ico (-U) 0, ∃ Ω2 r φ : ℝ × ℝ → ℝ,
      let R := regionI c Λ uIn
      let α := alphaC c
      let e₁ := 1 + α / (2 * c ^ 2) - α
      let φt : ℝ × ℝ → ℝ := fun q => φ q - garfinklePhi c q
      let γ : ℝ × ℝ → ℝ := fun q => Ω2 q / partialV R r q
      let γG := garfinkleGamma c
      let lΩ : ℝ × ℝ → ℝ := fun q => Real.log (Ω2 q)
      let lΩG : ℝ × ℝ → ℝ := fun q => Real.log (garfinkleOmega2 c q)
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ R Ω2 r φ) ∧
      HasCenterData R (phiCenterLog c) Ω2 r φ ∧
      (∀ p ∈ R,
        -- `prelim est I`
        |γ p - γG p| ≤ C * (|p.1| ^ ((2 - α) / 2) * |γG p|) ∧
        C⁻¹ * |γG p| ≤ |γ p| ∧ |γ p| ≤ C * |γG p| ∧
        |r p - garfinkleR p| ≤ C * (|p.1| ^ ((2 - α) / 2) * |p.2 - p.1|) ∧
        C⁻¹ * (|p.1| - |p.2|) ≤ r p ∧ r p ≤ C * (|p.1| - |p.2|) ∧
        -- `improved bound for dv r I`
        |partialV R r p - partialV R garfinkleR p| ≤ C * (r p ^ 2 * |p.1 / p.2| ^ (c ^ 2)) ∧
        |partialV R r p - partialV R garfinkleR p| ≤ C * |p.1| ^ (2 - α) ∧
        -- `bound for du r I`, `bound for r I`
        |partialU R r p - partialU R garfinkleR p| ≤
          C * min (r p ^ 2 * |p.1 / p.2| ^ (c ^ 2)) (r p * |p.1|) ∧
        |r p - garfinkleR p| ≤ C * min (r p ^ 3 * |p.1 / p.2| ^ (c ^ 2)) (r p ^ 2 * |p.1|) ∧
        -- `energy estimate phi I`
        (∫ v' in p.1..p.2, partialV R φt (p.1, v') ^ 2) +
            (∫ u' in p.1..p.2, partialU R φt (u', p.2) ^ 2) ≤
          C * (r p * |p.1| ^ (2 - α + α * ((1 - c ^ 2) / c ^ 2))) ∧
        -- `estimates for gamma I`
        |Real.log (γ p) - Real.log (γG p)| ≤ C * |p.1| ^ (2 - α) ∧
        C⁻¹ * |p.1 / p.2| ^ (c ^ 2) ≤ Ω2 p ∧ Ω2 p ≤ C * |p.1 / p.2| ^ (c ^ 2) ∧
        C⁻¹ * |p.1 / p.2| ^ (c ^ 2) ≤ γ p ∧ γ p ≤ C * |p.1 / p.2| ^ (c ^ 2) ∧
        -- `C0 phi I`
        |φt p| ≤ C * (r p * |p.1| ^ e₁) ∧
        -- `C1 phi I`
        |partialU R φt p| ≤ C * |p.1| ^ e₁ ∧
        |partialV R φt p| ≤ C * (|p.1| ^ (c ^ 2 + 1) * |p.2| ^ (-c ^ 2) + |p.1| ^ e₁) ∧
        -- `C1 v lapse I`, `C1 u lapse I`
        |partialV R lΩ p - partialV R lΩG p| ≤
          C * (|p.1| ^ (3 / 2 + α / (2 * c ^ 2) - α) / |p.2| ^ (1 / 2 : ℝ)) ∧
        |partialU R lΩ p - partialU R lΩG p| ≤ C * |p.1| ^ e₁ ∧
        -- L.1147
        |partialV R Ω2 p| ≤ C * (|p.1| ^ (c ^ 2) * |p.2| ^ (-c ^ 2 - 1)) ∧
        -- `C1 r I`
        |partialU R (partialV R (partialV R r)) p| ≤ C * |p.1 / p.2| ^ (c ^ 2 + 1) ∧
        |partialU R (partialU R (partialV R r)) p| ≤ C * |p.1 / p.2| ^ (c ^ 2) ∧
        |partialV R (partialV R r) p| ≤ C * (r p * |p.1 / p.2| ^ (c ^ 2 + 1)) ∧
        |partialU R (partialU R r) p| ≤ C * |p.1| ∧
        -- `C0 phi I improved r`, `C1 u phi I improved r`
        |φt p| ≤ C * min (r p ^ 3 * |p.1| ^ (c ^ 2 - 1 / 2) * |p.2| ^ (-c ^ 2 - 1 / 2))
          (r p ^ 2 * |p.1| ^ (c ^ 2 - 1 / 2) * |p.2| ^ (-c ^ 2 + 1 / 2)) ∧
        |partialU R φt p| ≤ C * min (r p ^ 2 * |p.1| ^ (c ^ 2 - 1 / 2) * |p.2| ^ (-c ^ 2 - 1 / 2))
          (r p * |p.1| ^ (c ^ 2 - 1 / 2) * |p.2| ^ (-c ^ 2 + 1 / 2)) ∧
        -- `C1 v phi I improved r`
        |partialV R φt p| ≤ C * (r p ^ 2 * |p.1| ^ (c ^ 2 - 1 / 2) * |p.2| ^ (-c ^ 2 - 1 / 2)) ∧
        |partialU R (partialV R φt) p| ≤
          C * (r p * |p.1| ^ (c ^ 2 - 1 / 2) * |p.2| ^ (-c ^ 2 - 1 / 2)) ∧
        -- `C1 lapse I improved r`
        |partialV R lΩ p - partialV R lΩG p| ≤
          C * (r p * |p.1| ^ (c ^ 2 + 1 / 2) * |p.2| ^ (-c ^ 2 - 1 / 2)) ∧
        |Ω2 p - garfinkleOmega2 c p| ≤
          C * (r p * |p.1| ^ (2 * c ^ 2 + 1 / 2) * |p.2| ^ (-2 * c ^ 2 + 1 / 2)) ∧
        -- `C2 phi I`
        |partialV R (partialV R φt) p| ≤ C * (r p * |p.1| ^ (c ^ 2) * |p.2| ^ (-c ^ 2 - 1)) ∧
        |partialU R (partialV R (partialV R φt)) p| ≤
          C * (|p.1| ^ (c ^ 2) * |p.2| ^ (-c ^ 2 - 1)) ∧
        -- `C1 u C2 v lapse I`
        |partialU R (partialV R (partialV R lΩ)) p - partialU R (partialV R (partialV R lΩG)) p| ≤
          C * (|p.1| ^ (c ^ 2) * |p.2| ^ (-c ^ 2 - 1)) ∧
        -- `C2v lapse I`
        |partialV R (partialV R lΩ) p - partialV R (partialV R lΩG) p + Λ / 2| ≤
          C * |p.1 / p.2| ^ (c ^ 2 + 1) ∧
        |partialV R (partialV R Ω2) p - partialV R (partialV R (garfinkleOmega2 c)) p| ≤
          C * |p.1 / p.2| ^ (2 * c ^ 2 + 3 / 2) ∧
        -- `C3 r I`
        |partialV R (partialV R (partialV R r)) p| ≤
          C * (|p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2 - 2)) ∧
        -- `C3 phi I`
        (p.1 < p.2 →
          |partialU R (partialV R (partialV R (partialV R
              (fun q => Real.sqrt (r q) * φt q)))) p| ≤
            C * (r p ^ (-(1 / 2) : ℝ) * |p.1| ^ (c ^ 2 + 1) * |p.2| ^ (-c ^ 2 - 2))) ∧
        |partialV R (partialV R (partialV R φt)) p| ≤
          C * (|p.1| ^ (c ^ 2 + 1) * |p.2| ^ (-c ^ 2 - 2)) ∧
        -- `C3 lapse I`
        |partialV R (partialV R (partialV R lΩ)) p - partialV R (partialV R (partialV R lΩG)) p| ≤
          C * (|p.1| ^ (c ^ 2 + 1) * |p.2| ^ (-c ^ 2 - 2))) ∧
      Tendsto (fun u : ℝ => |φ (u, u)|) (𝓝[<] 0) atTop :=
  CriticalCollapse.Ria279.mainPropositionRegionI Λ hΛ c hc₁ hc₂

end CriticalCollapse.Internal

end
