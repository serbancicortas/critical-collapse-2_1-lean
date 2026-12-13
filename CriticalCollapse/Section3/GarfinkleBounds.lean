-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import CriticalCollapse.Model.PartialU
public import CriticalCollapse.Model.PartialV
public import CriticalCollapse.Section3.GarfinklePhi
public import CriticalCollapse.Section3.GarfinkleOmega2
import CriticalCollapse.Internal.GarfinkleBounds

@[expose] public section

namespace CriticalCollapse

/-- **Proposition 3.2 (bounds)** (paper L.1024–1028, `bounds for phi0 up to 2 der`,
`bounds for phi0 3 der`, `bounds for Omega0`), with the explicit constants of Remark 3.1
(L.1030–1032) for general real `c`: `|c|` for the bounds on `φ_Gar` and `c²` for the bounds on
`log Ω²_Gar` (for `c² < 1` these imply the printed bounds with constant `1`). At every point
`(u, v)` of `D₀ = {u ≤ v < 0}`, with partial derivatives taken within `D₀`:
`|∂_u φ| ≤ |c| |u|⁻¹`, `|∂_v φ| ≤ |c| |uv|^{-1/2}`, `|∂_u ∂_v φ| ≤ |c| |u|^{-3/2} |v|^{-1/2}`,
`|∂_v² φ| ≤ |c| |u|^{-1/2} |v|^{-3/2}`, `|∂_u ∂_v² φ| ≤ |c| |uv|^{-3/2}`,
`|∂_v³ φ| ≤ |c| |u|^{-1/2} |v|^{-5/2}`, `|∂_v log Ω²| ≤ c² |v|⁻¹`, `|∂_v² log Ω²| ≤ c² |v|⁻²`,
where `φ = φ_Gar` and `Ω² = Ω²_Gar`. -/
theorem garfinkleBounds (c : ℝ) :
    let D := garfinkleDomain
    let φG := garfinklePhi c
    let lΩG : ℝ × ℝ → ℝ := fun q => Real.log (garfinkleOmega2 c q)
    ∀ p ∈ D,
      |partialU D φG p| ≤ |c| * |p.1| ^ (-1 : ℝ) ∧
      |partialV D φG p| ≤ |c| * |p.1 * p.2| ^ (-(1 / 2) : ℝ) ∧
      |partialU D (partialV D φG) p| ≤ |c| * (|p.1| ^ (-(3 / 2) : ℝ) * |p.2| ^ (-(1 / 2) : ℝ)) ∧
      |partialV D (partialV D φG) p| ≤ |c| * (|p.1| ^ (-(1 / 2) : ℝ) * |p.2| ^ (-(3 / 2) : ℝ)) ∧
      |partialU D (partialV D (partialV D φG)) p| ≤ |c| * |p.1 * p.2| ^ (-(3 / 2) : ℝ) ∧
      |partialV D (partialV D (partialV D φG)) p| ≤
        |c| * (|p.1| ^ (-(1 / 2) : ℝ) * |p.2| ^ (-(5 / 2) : ℝ)) ∧
      |partialV D lΩG p| ≤ c ^ 2 * |p.2| ^ (-1 : ℝ) ∧
      |partialV D (partialV D lΩG) p| ≤ c ^ 2 * |p.2| ^ (-2 : ℝ) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact CriticalCollapse.Internal.garfinkleBounds c
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end CriticalCollapse
-- FROZEN_ANCHOR_SUFFIX_END
