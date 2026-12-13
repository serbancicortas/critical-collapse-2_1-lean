module

public import CriticalCollapse.Proofs.GarfProv.Bounds
public import CriticalCollapse.Proofs.GarfProv.Solves
public import CriticalCollapse.Proofs.GarfProv.Unique

@[expose] public section

namespace CriticalCollapse.GarfProv

-- Frozen statement checks; no frozen theorem anchor is imported.
example : type_of% @garfinkleBounds_proof = (∀ (c : ℝ),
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
      |partialV D (partialV D lΩG) p| ≤ c ^ 2 * |p.2| ^ (-2 : ℝ) ) := rfl

example : type_of% @garfinkleSolves_proof = (∀ (c : ℝ),
    (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k 0 garfinkleDomain (garfinkleOmega2 c) garfinkleR
      (garfinklePhi c)) ∧
    HasCenterData garfinkleDomain (phiCenterLog c) (garfinkleOmega2 c) garfinkleR
      (garfinklePhi c) ) := rfl

example : type_of% @garfinkleUnique_proof = (∀ (c : ℝ) (Ω2 r φ : ℝ × ℝ → ℝ)
    (_hsol : IsDoubleNullSolution 2 0 garfinkleDomain Ω2 r φ)
    (_hcen : HasCenterData garfinkleDomain (phiCenterLog c) Ω2 r φ),
    Set.EqOn Ω2 (garfinkleOmega2 c) garfinkleDomain ∧ Set.EqOn r garfinkleR garfinkleDomain ∧
      Set.EqOn φ (garfinklePhi c) garfinkleDomain ) := rfl

end CriticalCollapse.GarfProv
