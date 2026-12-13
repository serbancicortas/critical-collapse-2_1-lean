module

public import CriticalCollapse.Proofs.CextO3.AreaToModel
public import CriticalCollapse.Proofs.CextO2.ForwardFull

@[expose] public section

namespace CriticalCollapse.CextO3

open Set CextO CextO2

/-- Graph node C3-FWD, conditional actual-family handoff
: the area-radius
`C^{3,alpha_n}` conclusion for the actual `C_eps^+` datum supplies C3-D1
in the model gauge, and a full-triangle C2 development is already maximal.
The remaining predecessor outputs are H4-AREA, C3-UPG(i), and the
MG-APP/GT-MAX2 full-triangle development. -/
theorem c3Fwd_of_area_inputs (hUpgrade : ClosedTriangleUpgradeStatement)
    {n : ℕ} (hn : 4 ≤ n) {Λ εfam ε V0 : ℝ} (hΛ : Λ < 0)
    (hε : ε ∈ Ioo 0 εfam) {rbg φbg Ω r φ : ℝ × ℝ → ℝ}
    (hd : ContDiffOn ℝ 3 (forwardDatum n rbg φbg V0 ε)
      (Icc 0 (forwardRadius rbg V0 ε)))
    (hHol : ∃ K : ℝ, ∀ x ∈ Icc 0 (forwardRadius rbg V0 ε),
      ∀ y ∈ Icc 0 (forwardRadius rbg V0 ε),
      |iteratedDerivWithin 3 (forwardDatum n rbg φbg V0 ε)
          (Icc 0 (forwardRadius rbg V0 ε)) x -
        iteratedDerivWithin 3 (forwardDatum n rbg φbg V0 ε)
          (Icc 0 (forwardRadius rbg V0 ε)) y| ≤
        K*|x-y|^forwardHolderExponent n)
    (hdev : IsDevelopment 2 Λ (forwardRadius rbg V0 ε)
      (forwardDatum n rbg φbg V0 ε)
      (domainOfDependence (forwardRadius rbg V0 ε)) Ω r φ) :
    IsMaximalDevelopment 3 Λ (forwardRadius rbg V0 ε)
        (forwardDatum n rbg φbg V0 ε)
        (domainOfDependence (forwardRadius rbg V0 ε)) Ω r φ ∧
      ContDiffOn ℝ 3 Ω (domainOfDependence (forwardRadius rbg V0 ε)) ∧
      ContDiffOn ℝ 4 r (domainOfDependence (forwardRadius rbg V0 ε)) ∧
      ContDiffOn ℝ 3 φ (domainOfDependence (forwardRadius rbg V0 ε)) := by
  exact c3Fwd_of_development_inputs hUpgrade hn hΛ hε
    (c3D1_of_area_input hdev.1 hd hHol) hdev

end CriticalCollapse.CextO3
