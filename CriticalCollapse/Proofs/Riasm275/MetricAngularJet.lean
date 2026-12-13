module

public import CriticalCollapse.Proofs.Riasm275.MetricOrbitDifferential

@[expose] public section
namespace CriticalCollapse.Riasm275.MetricBridge
open Set Filter Topology

/-- Paper L751 transformed to Cartesian coordinates: rho times the
directional derivative of the product of two radial unit projections. -/
noncomputable def angularCoefficient (p X Y Z : Fin 3 → ℝ) : ℝ :=
  (Z 1*X 1+Z 2*X 2)*radialProjection p Y+
    (Z 1*Y 1+Z 2*Y 2)*radialProjection p X-
    2*radialProjection p Z*radialProjection p X*radialProjection p Y

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810): spatial
coordinate dot products are bounded by the products of their coordinate
sum norms, without differentiability assumptions. -/
theorem spatialDot_bound (X Y : Fin 3 → ℝ) :
    |X 1*Y 1+X 2*Y 2| ≤ (|X 1|+|X 2|)*(|Y 1|+|Y 2|) := by
  calc
    _ ≤ |X 1*Y 1|+|X 2*Y 2| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul,abs_mul]
      nlinarith [mul_nonneg (abs_nonneg (X 1)) (abs_nonneg (Y 2)),
        mul_nonneg (abs_nonneg (X 2)) (abs_nonneg (Y 1))]

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810): the angular
factor in a first radial projection derivative stays uniformly bounded
at the axis. -/
theorem angularCoefficient_bound (p X Y Z : Fin 3 → ℝ) :
    |angularCoefficient p X Y Z| ≤
      4*(|X 1|+|X 2|)*(|Y 1|+|Y 2|)*(|Z 1|+|Z 2|) := by
  let A := |X 1|+|X 2|
  let B := |Y 1|+|Y 2|
  let C := |Z 1|+|Z 2|
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  calc
    _ ≤ |(Z 1*X 1+Z 2*X 2)*radialProjection p Y|+
        |(Z 1*Y 1+Z 2*Y 2)*radialProjection p X|+
        |2*radialProjection p Z*radialProjection p X*radialProjection p Y| := by
      unfold angularCoefficient
      have h₁ := abs_sub
        ((Z 1*X 1+Z 2*X 2)*radialProjection p Y+
          (Z 1*Y 1+Z 2*Y 2)*radialProjection p X)
        (2*radialProjection p Z*radialProjection p X*radialProjection p Y)
      have h₂ := abs_add_le ((Z 1*X 1+Z 2*X 2)*radialProjection p Y)
        ((Z 1*Y 1+Z 2*Y 2)*radialProjection p X)
      linarith
    _ = |Z 1*X 1+Z 2*X 2| *|radialProjection p Y|+
        |Z 1*Y 1+Z 2*Y 2| *|radialProjection p X|+
        2*|radialProjection p Z| *|radialProjection p X| *|radialProjection p Y| := by
      simp only [abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    _ ≤ (C*A)*B+(C*B)*A+2*C*A*B := by
      gcongr
      · exact spatialDot_bound Z X
      · exact radialProjection_bound p Y
      · exact spatialDot_bound Z Y
      · exact radialProjection_bound p X
      · exact radialProjection_bound p Z
      · exact radialProjection_bound p X
      · exact radialProjection_bound p Y
    _ = _ := by dsimp [A,B,C]; ring

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810): the actual
off-axis differential of the radial unit projection. -/
theorem radialProjection_hasFDeriv {p : Fin 3 → ℝ} (h0 : cartesianRadius p ≠ 0)
    (X : Fin 3 → ℝ) :
    HasFDerivAt (𝕜 := ℝ) (fun q => radialProjection q X)
      ((cartesianRadius p)⁻¹ •
        (X 1 • (ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ)+
          X 2 • (ContinuousLinearMap.proj (2 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ)-
          radialProjection p X • cartesianRadialCovector p)) p := by
  have h1 : HasFDerivAt (𝕜 := ℝ) (fun q : Fin 3 → ℝ => q 1)
      (ContinuousLinearMap.proj 1) p := hasFDerivAt_apply 1 p
  have h2 : HasFDerivAt (𝕜 := ℝ) (fun q : Fin 3 → ℝ => q 2)
      (ContinuousLinearMap.proj 2) p := hasFDerivAt_apply 2 p
  have hi := (hasDerivAt_inv h0).comp_hasFDerivAt p (cartesianRadius_hasFDeriv h0)
  have H := ((h1.mul_const (X 1)).add (h2.mul_const (X 2))).mul hi
  convert H using 1
  · funext q
    simp [radialProjection,div_eq_mul_inv]
    ring
  · apply ContinuousLinearMap.ext
    intro Z
    simp [radialProjection,cartesianRadialCovector,div_eq_mul_inv]
    field_simp
    ring

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810): differentiating
the angular part of the actual Cartesian metric off the axis gives a
bounded angular factor divided by rho. -/
theorem angularProduct_partial_off {E : Set (Fin 3 → ℝ)} {H : (Fin 3 → ℝ) → ℝ}
    {p : Fin 3 → ℝ} (hE : UniqueDiffWithinAt ℝ E p)
    (hH : DifferentiableWithinAt ℝ H E p) (h0 : cartesianRadius p ≠ 0)
    (X Y Z : Fin 3 → ℝ) :
    fderivWithin ℝ (fun q => H q*radialProjection q X*radialProjection q Y) E p Z =
      fderivWithin ℝ H E p Z*radialProjection p X*radialProjection p Y+
        H p/cartesianRadius p*angularCoefficient p X Y Z := by
  have Hf := ((hH.hasFDerivWithinAt.mul (radialProjection_hasFDeriv h0 X).hasFDerivWithinAt).mul
    (radialProjection_hasFDeriv h0 Y).hasFDerivWithinAt).fderivWithin hE
  change fderivWithin ℝ ((H * (fun q => radialProjection q X)) * (fun q => radialProjection q Y)) E p Z = _
  rw [Hf]
  simp [angularCoefficient,cartesianRadialCovector,radialProjection,div_eq_mul_inv]
  ring

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810,L807-L823):
the removable angular metric term is differentiable throughout the chart
when its coefficient has zero value and first jet on the axis. -/
theorem angularProduct_differentiable {D : Set (ℝ × ℝ)} {H : (Fin 3 → ℝ) → ℝ}
    (hH : DifferentiableOn ℝ H (cartesianDomain D))
    (ha : ∀ s, ![s,0,0] ∈ cartesianDomain D → H ![s,0,0] = 0 ∧
      HasFDerivWithinAt (𝕜 := ℝ) H 0 (cartesianDomain D) ![s,0,0])
    (X Y : Fin 3 → ℝ) :
    DifferentiableOn ℝ (fun p => H p*radialProjection p X*radialProjection p Y) (cartesianDomain D) := by
  intro p hp
  by_cases h0 : cartesianRadius p = 0
  · obtain ⟨hx,hy⟩ := coordinate_abs_le_radius p
    rw [h0] at hx hy
    have hx0 : p 1 = 0 := abs_nonpos_iff.mp hx
    have hy0 : p 2 = 0 := abs_nonpos_iff.mp hy
    have hep : p = ![p 0,0,0] := by ext i; fin_cases i <;> simp [hx0,hy0]
    obtain ⟨hval,hder⟩ := ha (p 0) (by simpa only [← hep] using hp)
    rw [← hep] at hval hder
    have hb (q : Fin 3 → ℝ) (_ : q ∈ cartesianDomain D) :
        |radialProjection q X*radialProjection q Y| ≤ (|X 1|+|X 2|)*(|Y 1|+|Y 2|) := by
      rw [abs_mul]
      exact mul_le_mul (radialProjection_bound q X) (radialProjection_bound q Y)
        (abs_nonneg _) (by positivity)
    have Hf := (zero_derivative_mul_bounded hder hval hb).differentiableWithinAt
    convert Hf using 1
    funext q
    ring
  · exact ((hH p hp).mul (radialProjection_hasFDeriv h0 X).differentiableAt.differentiableWithinAt).mul
      (radialProjection_hasFDeriv h0 Y).differentiableAt.differentiableWithinAt

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810,L807-L823):
an angular remainder has zero actual Cartesian second partial if its
first-partial coefficients and its quotient by rho have zero first jets.
These explicit analytic inputs are intermediate helper premises only. -/
theorem angularProduct_second_zero {D : Set (ℝ × ℝ)} {H : (Fin 3 → ℝ) → ℝ} {t : ℝ}
    (hE : UniqueDiffOn ℝ (cartesianDomain D))
    (hH : DifferentiableOn ℝ H (cartesianDomain D))
    (ha : ∀ s, ![s,0,0] ∈ cartesianDomain D → H ![s,0,0] = 0 ∧
      HasFDerivWithinAt (𝕜 := ℝ) H 0 (cartesianDomain D) ![s,0,0])
    (hp : ![t,0,0] ∈ cartesianDomain D) (X Y Z : Fin 3 → ℝ)
    (hpartial : HasFDerivWithinAt (𝕜 := ℝ)
      (fun p => fderivWithin ℝ H (cartesianDomain D) p Z) 0 (cartesianDomain D) ![t,0,0])
    (hdiv : HasFDerivWithinAt (𝕜 := ℝ) (fun p => H p/cartesianRadius p) 0
      (cartesianDomain D) ![t,0,0]) :
    HasFDerivWithinAt (𝕜 := ℝ)
      (fun p => fderivWithin ℝ (fun q => H q*radialProjection q X*radialProjection q Y)
        (cartesianDomain D) p Z) 0 (cartesianDomain D) ![t,0,0] := by
  have hb (p : Fin 3 → ℝ) (_ : p ∈ cartesianDomain D) :
      |radialProjection p X*radialProjection p Y| ≤ (|X 1|+|X 2|)*(|Y 1|+|Y 2|) := by
    rw [abs_mul]
    exact mul_le_mul (radialProjection_bound p X) (radialProjection_bound p Y)
      (abs_nonneg _) (by positivity)
  have hfd := (ha t hp).2.fderivWithin (hE _ hp)
  have hmain := zero_derivative_mul_bounded hpartial (by rw [hfd]; simp) hb
  have hrem := zero_derivative_mul_bounded hdiv
    (by simp [cartesianRadius])
    (fun p (_ : p ∈ cartesianDomain D) => angularCoefficient_bound p X Y Z)
  have HH : HasFDerivWithinAt (𝕜 := ℝ)
      (fun p => fderivWithin ℝ H (cartesianDomain D) p Z*radialProjection p X*radialProjection p Y+
        H p/cartesianRadius p*angularCoefficient p X Y Z) 0 (cartesianDomain D) ![t,0,0] := by
    convert hmain.add hrem using 1
    · funext p
      simp only [Pi.add_apply]
      ring
    · simp
  have he : EqOn
      (fun p => fderivWithin ℝ (fun q => H q*radialProjection q X*radialProjection q Y)
        (cartesianDomain D) p Z)
      (fun p => fderivWithin ℝ H (cartesianDomain D) p Z*radialProjection p X*radialProjection p Y+
        H p/cartesianRadius p*angularCoefficient p X Y Z) (cartesianDomain D) := by
    intro p hpd
    dsimp only
    by_cases h0 : cartesianRadius p = 0
    · obtain ⟨hx,hy⟩ := coordinate_abs_le_radius p
      rw [h0] at hx hy
      have hx0 : p 1 = 0 := abs_nonpos_iff.mp hx
      have hy0 : p 2 = 0 := abs_nonpos_iff.mp hy
      have hep : p = ![p 0,0,0] := by ext i; fin_cases i <;> simp [hx0,hy0]
      obtain ⟨hval,hder⟩ := ha (p 0) (by simpa only [← hep] using hpd)
      rw [← hep] at hval hder
      have Hf := zero_derivative_mul_bounded hder hval hb
      have hefun : (fun q => H q*radialProjection q X*radialProjection q Y) =
          (fun q => H q*(radialProjection q X*radialProjection q Y)) := by funext q; ring
      rw [hefun,Hf.fderivWithin (hE _ hpd),hder.fderivWithin (hE _ hpd)]
      simp [h0]
    · exact angularProduct_partial_off (hE _ hpd) (hH _ hpd) h0 X Y Z
  exact HH.congr he (he hp)

end CriticalCollapse.Riasm275.MetricBridge
