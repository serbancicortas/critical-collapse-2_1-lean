module

public import CriticalCollapse.Proofs.Cxt273.Upgrade
public import CriticalCollapse.Proofs.CextO2.Forward

@[expose] public section
namespace CriticalCollapse.Cxt273
open Set CentreExt DoubleNull Loc4b YClass CextO CextO2

/-- C3-UPG(i), the full-triangle instance consumed by
C3-FWD: positivity is discharged on all of T,
including its top vertex, from the actual C2 development. -/
theorem c3Upg_fullTriangle {Λ α R : ℝ} {d : ℝ → ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hα : 1/2 < α ∧ α < 1) (hd : MemY3 α R d)
    (hdev : IsDevelopment 2 Λ R d (domainOfDependence R) Ω r φ) :
    IsDevelopment 3 Λ R d (domainOfDependence R) Ω r φ := by
  obtain ⟨ho,hr,hp,_,_,_⟩ := c3Upg_classical_tracked hΛ hα (by linarith [hdev.1] : 0 < 2*R)
    le_rfl hdev hd Subset.rfl (classicalContinuation_outgoingPositive hΛ.le hdev)
  have hs := hdev.2.2.2.2.2.1
  apply c3Fwd_isDevelopment_three_of_solution hdev
  exact ⟨by norm_num,hs.2.1,ho,hr,hp,hs.2.2.2.2.2.1,hs.2.2.2.2.2.2⟩

/-- A:classicalContinuation (C3-FWD). C3 area data with any third-Holder
exponent greater than one half upgrade every full-triangle C2 development.
The exponent reduction and all positivity inputs are proved internally. -/
theorem classicalContinuation (Λ : ℝ) (hΛ : Λ < 0) (R : ℝ) (d : ℝ → ℝ)
    (hd : ContDiffOn ℝ 3 d (Icc 0 R)) (α : ℝ) (hα : 1/2 < α) (K : ℝ)
    (hHolder : ∀ x ∈ Icc 0 R, ∀ y ∈ Icc 0 R,
      |iteratedDerivWithin 3 d (Icc 0 R) x-iteratedDerivWithin 3 d (Icc 0 R) y| ≤ K*|x-y|^α)
    (Ω r φ : ℝ × ℝ → ℝ) (hdev : IsDevelopment 2 Λ R d (domainOfDependence R) Ω r φ) :
    IsDevelopment 3 Λ R d (domainOfDependence R) Ω r φ := by
  obtain ⟨hβ0,hβ1,hdY,_⟩ := classicalContinuation_dataClass hdev.1 hα hd hHolder
  exact c3Upg_fullTriangle hΛ ⟨hβ0,hβ1⟩ hdY hdev

end CriticalCollapse.Cxt273
