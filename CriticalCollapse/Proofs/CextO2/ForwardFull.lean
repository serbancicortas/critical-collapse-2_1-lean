module

public import CriticalCollapse.Proofs.CextO2.Assembly

@[expose] public section

namespace CriticalCollapse.CextO2

open Set CentreExt CextO

/-- Graph node C3-FWD, full-triangle input reduction
(C3-FWD#maximal-c2-is-T): maximality
is automatic for an actual C2 development on all T. Thus the remaining
geometric input is only that full-triangle development, together with the
actual C3-D1 and C3-UPG regularity conclusions. -/
theorem c3Fwd_of_development_inputs (hUpgrade : ClosedTriangleUpgradeStatement)
    {n : ℕ} (hn : 4 ≤ n) {Λ εfam ε V0 : ℝ} (hΛ : Λ < 0) (hε : ε ∈ Ioo 0 εfam)
    {rbg φbg Ω r φ : ℝ × ℝ → ℝ}
    (hD1 : ContDiffOn ℝ 3 (fun v => forwardDatum n rbg φbg V0 ε (v/2))
        (Icc 0 (2*forwardRadius rbg V0 ε)) ∧
      ∃ C : ℝ, ∀ x ∈ Icc 0 (2*forwardRadius rbg V0 ε), ∀ y ∈ Icc 0 (2*forwardRadius rbg V0 ε),
        |iteratedDerivWithin 3 (fun v => forwardDatum n rbg φbg V0 ε (v/2))
            (Icc 0 (2*forwardRadius rbg V0 ε)) x -
          iteratedDerivWithin 3 (fun v => forwardDatum n rbg φbg V0 ε (v/2))
            (Icc 0 (2*forwardRadius rbg V0 ε)) y| ≤ C*|x-y|^forwardHolderExponent n)
    (hdev : IsDevelopment 2 Λ (forwardRadius rbg V0 ε)
      (forwardDatum n rbg φbg V0 ε) (domainOfDependence (forwardRadius rbg V0 ε)) Ω r φ) :
    IsMaximalDevelopment 3 Λ (forwardRadius rbg V0 ε) (forwardDatum n rbg φbg V0 ε)
        (domainOfDependence (forwardRadius rbg V0 ε)) Ω r φ ∧
      ContDiffOn ℝ 3 Ω (domainOfDependence (forwardRadius rbg V0 ε)) ∧
      ContDiffOn ℝ 4 r (domainOfDependence (forwardRadius rbg V0 ε)) ∧
      ContDiffOn ℝ 3 φ (domainOfDependence (forwardRadius rbg V0 ε)) := by
  exact c3Fwd_of_upgrade_inputs hUpgrade hn hΛ hε hD1
    (isMaximalDevelopment_of_fullTriangle hdev)

end CriticalCollapse.CextO2
