module

public import CriticalCollapse.Proofs.Riasm275.MetricCartesianContinuous

@[expose] public section
namespace CriticalCollapse.Riasm275.MetricBridge
open Set

/-- Paper L751: regular squared-radius coordinates (t,x²+y²), used to
express the even radial coefficients of the Cartesian metric. -/
noncomputable def cartesianSquarePoint (p : Fin 3 → ℝ) : ℝ × ℝ :=
  (p 0,p 1^2+p 2^2)

/-- Graph node RIA-SG, regular-centre bridge (arXiv v1 L.810): squared
Cartesian radius is the sum of squares, including on the axis. -/
theorem cartesianRadius_sq (p : Fin 3 → ℝ) :
    cartesianRadius p ^ 2 = p 1 ^ 2 + p 2 ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Graph node RIA-SG, regular-centre bridge (arXiv v1 L.810,L807-L823):
if the even radial coefficients have been obtained, polar division cancels
and the Cartesian metric has an explicit formula with no singular factors.
The factorization premises are an analysis input to this helper, not an
assumption of any node export. -/
theorem cartesianMetric_eq_of_factors {Ω r B C : ℝ × ℝ → ℝ}
    {p : Fin 3 → ℝ}
    (hΩ : Ω (cartesianOrbitPoint p) =
      1+cartesianRadius p^2*C (cartesianSquarePoint p))
    (hr : r (cartesianOrbitPoint p) =
      cartesianRadius p*(1+cartesianRadius p^2*B (cartesianSquarePoint p)))
    (X Y : Fin 3 → ℝ) :
    cartesianMetric Ω r p X Y =
      -(1+(p 1^2+p 2^2)*C (cartesianSquarePoint p))*X 0*Y 0 +
      (1+(p 1^2+p 2^2)*B (cartesianSquarePoint p))^2*(X 1*Y 1+X 2*Y 2) +
      (C (cartesianSquarePoint p)-2*B (cartesianSquarePoint p)-
        (p 1^2+p 2^2)*B (cartesianSquarePoint p)^2) *
        (p 1*X 1+p 2*X 2)*(p 1*Y 1+p 2*Y 2) := by
  by_cases h0 : cartesianRadius p = 0
  · obtain ⟨h1,h2⟩ := coordinate_abs_le_radius p
    rw [h0] at h1 h2
    have hx : p 1 = 0 := abs_nonpos_iff.mp h1
    have hy : p 2 = 0 := abs_nonpos_iff.mp h2
    simp [cartesianMetric,h0,hΩ,hx,hy]
    ring
  · simp only [cartesianMetric,h0,↓reduceIte]
    unfold cartesianForm
    rw [hΩ,hr,← cartesianRadius_sq p]
    field_simp
    ring

/-- Graph node RIA-SG, regular-centre bridge (arXiv v1 L.810,L807-L823):
C² even squared-radius factors suffice for C² Cartesian metric regularity.
Every smoothness assumption is on the specified factor domain S. -/
theorem cartesianMetric_contDiff_of_factors {D S : Set (ℝ × ℝ)}
    {Ω r B C : ℝ × ℝ → ℝ}
    (hB : ContDiffOn ℝ 2 B S) (hC : ContDiffOn ℝ 2 C S)
    (hmap : MapsTo cartesianSquarePoint (cartesianDomain D) S)
    (hΩ : ∀ p ∈ cartesianDomain D, Ω (cartesianOrbitPoint p) =
      1+cartesianRadius p^2*C (cartesianSquarePoint p))
    (hr : ∀ p ∈ cartesianDomain D, r (cartesianOrbitPoint p) =
      cartesianRadius p*(1+cartesianRadius p^2*B (cartesianSquarePoint p)))
    (X Y : Fin 3 → ℝ) :
    ContDiffOn ℝ 2 (fun p => cartesianMetric Ω r p X Y) (cartesianDomain D) := by
  have hsq : ContDiff ℝ 2 cartesianSquarePoint := by unfold cartesianSquarePoint; fun_prop
  have hBc : ContDiffOn ℝ 2 (fun p => B (cartesianSquarePoint p)) (cartesianDomain D) :=
    hB.comp hsq.contDiffOn hmap
  have hCc : ContDiffOn ℝ 2 (fun p => C (cartesianSquarePoint p)) (cartesianDomain D) :=
    hC.comp hsq.contDiffOn hmap
  have hform : ContDiffOn ℝ 2 (fun p : Fin 3 → ℝ =>
      -(1+(p 1^2+p 2^2)*C (cartesianSquarePoint p))*X 0*Y 0 +
      (1+(p 1^2+p 2^2)*B (cartesianSquarePoint p))^2*(X 1*Y 1+X 2*Y 2) +
      (C (cartesianSquarePoint p)-2*B (cartesianSquarePoint p)-
        (p 1^2+p 2^2)*B (cartesianSquarePoint p)^2) *
        (p 1*X 1+p 2*X 2)*(p 1*Y 1+p 2*Y 2)) (cartesianDomain D) := by
    have hz : ContDiffOn ℝ 2 (fun p : Fin 3 → ℝ => p 1^2+p 2^2) (cartesianDomain D) := by
      fun_prop
    have hX : ContDiffOn ℝ 2 (fun p : Fin 3 → ℝ => p 1*X 1+p 2*X 2) (cartesianDomain D) := by
      fun_prop
    have hY : ContDiffOn ℝ 2 (fun p : Fin 3 → ℝ => p 1*Y 1+p 2*Y 2) (cartesianDomain D) := by
      fun_prop
    exact ((((contDiffOn_const.add (hz.mul hCc)).neg.mul contDiffOn_const).mul contDiffOn_const).add
      (((contDiffOn_const.add (hz.mul hBc)).pow 2).mul contDiffOn_const)).add
      ((((hCc.sub (contDiffOn_const.mul hBc)).sub (hz.mul (hBc.pow 2))).mul hX).mul hY)
  exact hform.congr (fun p hp => cartesianMetric_eq_of_factors (hΩ p hp) (hr p hp) X Y)

end CriticalCollapse.Riasm275.MetricBridge
