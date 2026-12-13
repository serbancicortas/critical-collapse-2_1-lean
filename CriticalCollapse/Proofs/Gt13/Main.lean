module

public import CriticalCollapse.Proofs.Gt13.Canonical
public import CriticalCollapse.Proofs.Gt13.Uniqueness

/-!
# GT-13(a–c): the flat model

, with the vertex-friendly formula at L.450–456.
The finite domain is the frozen domainOfDependence (ell/2), i.e. 0<=u<=v<=ell.
The positive length is a domain parameter, not an analytic smallness assumption.
At v=0 we retain the actual cone value F(0), as in landed FL-AB.
-/

@[expose] public section

namespace CriticalCollapse.Gt13

open Real Set MeasureTheory intervalIntegral
open CriticalCollapse.Flat CriticalCollapse.Abel

/-- Graph node GT-13(c): among all regular
flat solutions, the field represented by C2 centre data is the unique solution
with its cone values. Only the node's C1 boundary and C2 interior regularity
is imposed on the competing solution. -/
theorem gt13_unique_regular_representation {ℓ : ℝ} (hℓ : 0 < ℓ)
    {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) {φ : ℝ × ℝ → ℝ}
    (hφ : RegularFlatSolution ℓ φ)
    (hc : ∀ v ∈ Icc 0 ℓ, φ (0, v) = centreField F (0, v)) :
    EqOn φ (centreField F) (domainOfDependence (ℓ / 2)) :=
  gt13_regular_unique hℓ hφ (gt13_centreField_regular hF) hc

/-- Graph node GT-13, parts
(a)–(c): the centre representation solves the flat equation and extends C2
through the centre; its cone values have the Abel integral and both inversion
formulas; arbitrary regular flat solutions are determined by their cone values,
so this represented field is the unique regular solution with those data. -/
theorem gt13 {ℓ : ℝ} (hℓ : 0 < ℓ) {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) :
    ContDiff ℝ 2 (centreField F) ∧
    (∀ t, centreField F (t, t) = F t) ∧
    (∀ t, HasDerivAt (fun ρ => flatA F t ρ) 0 0) ∧
    (∀ t ρ, 0 < ρ →
      deriv (fun r => deriv (fun r' => flatA F t r') r) ρ +
        ρ⁻¹ * deriv (fun r => flatA F t r) ρ -
        deriv (fun s => deriv (fun s' => flatA F s' ρ) s) t = 0) ∧
    (∀ v, 0 < v → centreField F (0, v) =
      (1 / π) * ∫ τ in (0 : ℝ)..v, F τ * (τ * (v - τ)) ^ (-(1 / 2 : ℝ))) ∧
    (let f := fun v => centreField F (0, v);
      EqOn F (abelInverse ℓ f) (Icc 0 ℓ) ∧
      (∀ τ ∈ Icc 0 ℓ, F τ = f 0 + Real.sqrt τ *
        ∫ σ in (0 : ℝ)..τ, deriv f σ * (τ - σ) ^ (-(1 / 2 : ℝ))) ∧
      (∀ τ ∈ Icc 0 ℓ, F τ = f 0 + τ * ∫ x in (0 : ℝ)..1,
        deriv f (τ * x) * (1 - x) ^ (-(1 / 2 : ℝ)))) ∧
    RegularFlatSolution ℓ (centreField F) ∧
    (∀ φ : ℝ × ℝ → ℝ, RegularFlatSolution ℓ φ →
      (∀ v ∈ Icc 0 ℓ, φ (0, v) = centreField F (0, v)) →
      EqOn φ (centreField F) (domainOfDependence (ℓ / 2))) ∧
    (∀ φ ψ : ℝ × ℝ → ℝ, RegularFlatSolution ℓ φ → RegularFlatSolution ℓ ψ →
      (∀ v ∈ Icc 0 ℓ, φ (0, v) = ψ (0, v)) →
      EqOn φ ψ (domainOfDependence (ℓ / 2))) := by
  obtain ⟨_, hreg, hcentre, hneumann, hwave⟩ := gt13_centreRepresentation hF
  exact ⟨hreg, hcentre, hneumann, hwave, (gt13_coneValues F).2,
    gt13_recover_centreData hℓ hF, gt13_centreField_regular hF,
    fun _ hφ hc => gt13_unique_regular_representation hℓ hF hφ hc,
    fun _ _ hφ hψ hc => gt13_regular_unique hℓ hφ hψ hc⟩

end CriticalCollapse.Gt13
