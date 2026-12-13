-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import CriticalCollapse.Model.IsDoubleNullSolution
public import CriticalCollapse.Section2.HasCenterData
public import CriticalCollapse.Section3.RegionI
public import CriticalCollapse.Section3.PhiCenterLog
public import CriticalCollapse.Section3.GarfinklePhi
public import CriticalCollapse.Section3.GarfinkleOmega2
import CriticalCollapse.Internal.RegionIExistence

@[expose] public section

namespace CriticalCollapse

open Filter Topology

/-- **Proposition 3.1** (the region near the centre; paper L.908–920), joint form. Let `Λ < 0` and
`3/4 ≤ c² < 1` with either sign of `c`; put `α = c²(c² + 1)`.
For `|u_in|` sufficiently small in terms of `c` and `Λ` (the threshold `U` and the constant `C`
depend only on `c`, `Λ`), there is a solution
`(Ω², r, φ)` of the double-null system on `ℛ^I = regionI c Λ u_in` which is `C^∞` (as
`∀ k ≥ 2, IsDoubleNullSolution k`), is in a centre-normalized gauge with centre data
`φ_Γ(u) = -c log(-u)` (Def. 2.4), satisfies the quantitative estimates below, and is singular
at `b_Γ = (0, 0)` in the sense `|φ(u, u)| → +∞` as `u → 0⁻` for either sign of the data.

The estimates hold at every `(u, v) ∈ ℛ^I`, with one constant `C`; `x ≲ y` is read as
`|x| ≤ C y`, and `x ∼ y` as `C⁻¹ y ≤ x ≤ C y`. Tildes denote differences with the Garfinkle
approximation of parameter `c`, `γ = Ω² / ∂_v r`, and all partial derivatives are taken within
`ℛ^I`. They are the final forms on `ℛ^I` of the §3.2.1 bounds `prelim est I` (L.1059–1061),
`improved bound for dv r I` (L.1066–1068), `bound for du r I`, `bound for r I` (L.1071–1072),
`energy estimate phi I`, `estimates for gamma I` (L.1110–1115), and the §3.2.2 bounds
`C0 phi I` (L.1125–1127), `C1 phi I` (L.1140), `C1 v lapse I`, `C1 u lapse I` (L.1144–1145),
L.1147, `C1 r I` (L.1149), `C0 phi I improved r` … `C1 lapse I improved r` (L.1161–1164),
`C2 phi I` (L.1171), `C1 u C2 v lapse I` (L.1177), `C2v lapse I` (L.1185), `C3 r I` (L.1194),
`C3 phi I` (L.1204, its first bound away from `Γ`, where its right side is finite) and
`C3 lapse I` (L.1211), in this order. -/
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
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact CriticalCollapse.Internal.regionIExistence Λ hΛ c hc₁ hc₂
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end CriticalCollapse
-- FROZEN_ANCHOR_SUFFIX_END
