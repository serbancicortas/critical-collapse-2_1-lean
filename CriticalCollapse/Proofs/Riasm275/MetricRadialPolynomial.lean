module

public import CriticalCollapse.Proofs.Riasm275.MetricLapseExpansion

@[expose] public section
namespace CriticalCollapse.Riasm275.MetricBridge
open Set Asymptotics

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810; RI-GAPS-A
L135-L136): first differential of the regular cubic radial model. -/
theorem radialCubic_hasFDeriv (b : ℝ) (q : ℝ × ℝ) :
    HasFDerivAt (𝕜 := ℝ) (fun z => radialCoordinate z+b*radialCoordinate z^3)
      ((1+3*b*radialCoordinate q^2) • radialCovector) q := by
  have hρ := radialCoordinate_hasFDeriv q
  have H := hρ.add ((hρ.pow 3).const_mul b)
  convert H using 1
  apply ContinuousLinearMap.ext
  intro e
  simp
  ring

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810; RI-GAPS-A
L135-L136): second differential of the regular cubic radial model's
first differential, as an actual Cartesian-product linear map. -/
theorem radialCubic_first_hasFDeriv (b : ℝ) (q : ℝ × ℝ) :
    HasFDerivAt (𝕜 := ℝ) (fun z => (1+3*b*radialCoordinate z^2) • radialCovector)
      ((6*b*radialCoordinate q) • radialCovector.smulRight radialCovector) q := by
  have H := ((((radialCoordinate_hasFDeriv q).pow 2).const_mul (3*b)).const_add 1).smul_const
    radialCovector
  convert H using 1
  apply ContinuousLinearMap.ext
  intro e
  apply ContinuousLinearMap.ext
  intro v
  simp
  ring

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810; RI-GAPS-A
L135-L136): the cubic radial model has constant full third differential. -/
theorem radialCubic_second_hasFDeriv (b : ℝ) (q : ℝ × ℝ) :
    HasFDerivAt (𝕜 := ℝ)
      (fun z => (6*b*radialCoordinate z) • radialCovector.smulRight radialCovector)
      ((6*b) • radialCovector.smulRight (radialCovector.smulRight radialCovector)) q := by
  apply HasFDerivAt.of_isLittleOTVS
  apply (IsLittleOTVS.zero _ _).congr_left
  intro z
  apply ContinuousLinearMap.ext
  intro d
  apply ContinuousLinearMap.ext
  intro v
  simp [radialCovector,radialCoordinate]
  ring

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810; RI-GAPS-A
L135-L136): all three frozen within-domain differentials of the regular
cubic radial model agree with its ordinary polynomial differentials. -/
theorem radialCubic_within_jets {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D)
    (b : ℝ) {q : ℝ × ℝ} (hq : q ∈ D) :
    fderivWithin ℝ (fun z => radialCoordinate z+b*radialCoordinate z^3) D q =
      (1+3*b*radialCoordinate q^2) • radialCovector ∧
    fderivWithin ℝ (fderivWithin ℝ (fun z => radialCoordinate z+b*radialCoordinate z^3) D) D q =
      (6*b*radialCoordinate q) • radialCovector.smulRight radialCovector ∧
    fderivWithin ℝ (fderivWithin ℝ
      (fderivWithin ℝ (fun z => radialCoordinate z+b*radialCoordinate z^3) D) D) D q =
      (6*b) • radialCovector.smulRight (radialCovector.smulRight radialCovector) := by
  have h1 : EqOn (fderivWithin ℝ (fun z => radialCoordinate z+b*radialCoordinate z^3) D)
      (fun z => (1+3*b*radialCoordinate z^2) • radialCovector) D := by
    intro z hz
    exact (radialCubic_hasFDeriv b z).hasFDerivWithinAt.fderivWithin (hD z hz)
  have h2 : EqOn (fderivWithin ℝ
      (fderivWithin ℝ (fun z => radialCoordinate z+b*radialCoordinate z^3) D) D)
      (fun z => (6*b*radialCoordinate z) • radialCovector.smulRight radialCovector) D := by
    intro z hz
    rw [fderivWithin_congr h1 (h1 hz)]
    exact (radialCubic_first_hasFDeriv b z).hasFDerivWithinAt.fderivWithin (hD z hz)
  refine ⟨h1 hq,h2 hq,?_⟩
  rw [fderivWithin_congr h2 (h2 hq)]
  exact (radialCubic_second_hasFDeriv b q).hasFDerivWithinAt.fderivWithin (hD q hq)

end CriticalCollapse.Riasm275.MetricBridge
