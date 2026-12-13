module

public import CriticalCollapse.Model.DomainOfDependence
public import CriticalCollapse.Model.InitialCone
public import CriticalCollapse.Model.CenterLine
public import CriticalCollapse.Model.HawkingMass
public import CriticalCollapse.Model.IsDoubleNullSolution

@[expose] public section

namespace CriticalCollapse

/-- `(D, Ω², r, φ)` is a `C^k` development, in the model double-null gauge, of the
characteristic data `φd` (scalar field as a function of the area radius) on the finite initial
cone `C_in^+ = {u = 0, 0 ≤ r ≤ r_in}`:
* the outer radius is positive, `0 < r_in`;
* `D` is a relatively open past subset of the domain of dependence containing the initial cone;
* `(Ω², r, φ)` is a `C^k` double-null solution on `D`;
* regular centre: on `D`, `r ≥ 0` with `r = 0` exactly on the centre `Γ = {u = v}`, and the
  Hawking mass vanishes on `Γ`;
* gauge and data: `r = v / 2` and `φ = φd (v / 2)` along the initial cone. -/
def IsDevelopment (k : ℕ) (Λ rIn : ℝ) (φd : ℝ → ℝ) (D : Set (ℝ × ℝ))
    (Ω2 r φ : ℝ × ℝ → ℝ) : Prop :=
  0 < rIn ∧
  D ⊆ domainOfDependence rIn ∧
  (∃ U : Set (ℝ × ℝ), IsOpen U ∧ D = U ∩ domainOfDependence rIn) ∧
  (∀ p ∈ D, ∀ q ∈ domainOfDependence rIn, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ D) ∧
  initialCone rIn ⊆ D ∧
  IsDoubleNullSolution k Λ D Ω2 r φ ∧
  (∀ p ∈ D, 0 ≤ r p ∧ (r p = 0 ↔ p ∈ centerLine)) ∧
  (∀ p ∈ D, p ∈ centerLine → hawkingMass Λ D Ω2 r p = 0) ∧
  (∀ p ∈ initialCone rIn, r p = p.2 / 2 ∧ φ p = φd (p.2 / 2))

end CriticalCollapse
