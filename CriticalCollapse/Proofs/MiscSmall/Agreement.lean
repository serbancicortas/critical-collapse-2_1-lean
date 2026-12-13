module

public import CriticalCollapse.Proofs.C3xK.CentreParity

@[expose] public section

namespace CriticalCollapse.MiscSmall

open Set Gt36Q.Gluing C3xK

/-- Graph node P:non-collapsing-data-definition#agreement-with-future-development
(main-2026-12-04.tex L2377; SWEEP2 §7.10): under the contract's VP-8
model reading, the backward and forward classical pieces glue, retaining
all forward field values on the whole forward domain. BN-09 supplies the
regularity across the cone, including its centre vertex. -/
theorem nonCollapsingData_agreementWithFutureDevelopment
    {DL DR : Set (ℝ × ℝ)} {a b Λ : ℝ}
    {ΩL rL φL ΩR rR φR : ℝ × ℝ → ℝ} (G : BN09Geometry DL DR a b)
    (hL : IsDoubleNullSolution 3 Λ DL ΩL rL φL)
    (hR : IsDoubleNullSolution 3 Λ DR ΩR rR φR)
    (hRCL : GluingRegularCentre Λ DL ΩL rL)
    (hRCR : GluingRegularCentre Λ DR ΩR rR)
    (hΩ : ∀ v ∈ Icc a b, ΩL (a,v) = ΩR (a,v))
    (hr : ∀ v ∈ Icc a b, rL (a,v) = rR (a,v))
    (hφ : ∀ v ∈ Icc a b, φL (a,v) = φR (a,v)) :
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      EqOn Ω ΩL DL ∧ EqOn Ω ΩR DR ∧ EqOn r rL DL ∧ EqOn r rR DR ∧
      EqOn φ φL DL ∧ EqOn φ φR DR ∧
      ContDiffOn ℝ 3 Ω (DL ∪ DR) ∧ ContDiffOn ℝ 4 r (DL ∪ DR) ∧
      ContDiffOn ℝ 3 φ (DL ∪ DR) :=
  bn09_gluing G hL hR hRCL hRCR hΩ hr hφ

end CriticalCollapse.MiscSmall
