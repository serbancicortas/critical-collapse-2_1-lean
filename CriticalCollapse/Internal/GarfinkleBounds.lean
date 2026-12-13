module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import CriticalCollapse.Model.PartialU
public import CriticalCollapse.Model.PartialV
public import CriticalCollapse.Section3.GarfinklePhi
public import CriticalCollapse.Section3.GarfinkleOmega2
public import CriticalCollapse.Proofs.GarfProv.Bounds

/-!
# Provider for `CriticalCollapse.garfinkleBounds`

Implementation module registered in the frozen-anchor manifest. Sealed under
: it restates the frozen statement verbatim and proves it by the audited
landed proof `CriticalCollapse.GarfProv.garfinkleBounds_proof`. It must not import the
frozen anchor `CriticalCollapse.Section3.GarfinkleBounds`.
-/

public section

namespace CriticalCollapse.Internal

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
  CriticalCollapse.GarfProv.garfinkleBounds_proof c

end CriticalCollapse.Internal

end
