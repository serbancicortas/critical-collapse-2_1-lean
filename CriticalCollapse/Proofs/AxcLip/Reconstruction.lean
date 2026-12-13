module

public import CriticalCollapse.Proofs.AxcLip.EdgeData
public import CriticalCollapse.Proofs.AxcLip.IntegralBounds

@[expose] public section

namespace CriticalCollapse.AxcLip

open Set MeasureTheory AxcK3Verified

/-- The explicit coefficient A_U in CTMAIN-ORDER §B.4 L.299. Its equality
with the frozen partialV of reconstructedR is a separate calculus obligation. -/
noncomputable def coefficientA {η : ℝ} (e : Edges) (ηe : ℝ) (U : Input η)
    (z : ℝ × ℝ) : ℝ :=
  derivWithin e.r₂ (Icc 0 ηe) z.2 + ∫ t in (0 : ℝ)..z.1, representative U.gr (t, z.2)

/-- The explicit coefficient B_U in CTMAIN-ORDER §B.4 L.299. Its equality
with the frozen partialU of reconstructedR is a separate calculus obligation. -/
noncomputable def coefficientB {η : ℝ} (e : Edges) (ηe : ℝ) (U : Input η)
    (z : ℝ × ℝ) : ℝ :=
  derivWithin e.r₁ (Icc 0 ηe) z.1 + ∫ t in (0 : ℝ)..z.2, representative U.gr (z.1, t)

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 L.309): differences
of bounded measurable line integrals are bounded by length times distance. -/
theorem line_integral_difference_le {f g : ℝ → ℝ} {M N D x : ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hM : ∀ t, |f t| ≤ M) (hN : ∀ t, |g t| ≤ N)
    (hD : ∀ t, |f t - g t| ≤ D) (hx : 0 ≤ x) :
    |(∫ t in (0 : ℝ)..x, f t) - ∫ t in (0 : ℝ)..x, g t| ≤ x * D := by
  rw [← intervalIntegral.integral_sub (bounded_intervalIntegrable hf hM)
    (bounded_intervalIntegrable hg hN)]
  simpa only [Real.norm_eq_abs, sub_zero, abs_of_nonneg hx, mul_comm] using
    (intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := x)
      (fun t _ => show ‖f t - g t‖ ≤ D by simpa only [Real.norm_eq_abs] using hD t))

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 step 4, L.309):
the explicit A_U coefficient has difference bounded by x d_r. -/
theorem coefficientA_sub_le {η : ℝ} (hη : 0 ≤ η) (e : Edges) (ηe : ℝ)
    (U V : Input η) {x y : ℝ} (hx : 0 ≤ x) :
    |coefficientA e ηe U (x, y) - coefficientA e ηe V (x, y)| ≤
      x * ‖U.gr - V.gr‖ := by
  simpa only [coefficientA, add_sub_add_left_eq_sub, Function.comp_apply, id_eq] using
    (line_integral_difference_le
      ((representative_measurable hη U.gr).comp (measurable_id.prodMk measurable_const))
      ((representative_measurable hη V.gr).comp (measurable_id.prodMk measurable_const))
      (fun t => representative_abs_le_norm U.gr (t, y))
      (fun t => representative_abs_le_norm V.gr (t, y))
      (fun t => representative_sub_abs_le_norm U.gr V.gr (t, y)) hx)

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 step 4, L.309):
the explicit B_U coefficient has difference bounded by y d_r. -/
theorem coefficientB_sub_le {η : ℝ} (hη : 0 ≤ η) (e : Edges) (ηe : ℝ)
    (U V : Input η) {x y : ℝ} (hy : 0 ≤ y) :
    |coefficientB e ηe U (x, y) - coefficientB e ηe V (x, y)| ≤
      y * ‖U.gr - V.gr‖ := by
  simpa only [coefficientB, add_sub_add_left_eq_sub, Function.comp_apply, id_eq] using
    (line_integral_difference_le
      ((representative_measurable hη U.gr).comp (measurable_const.prodMk measurable_id))
      ((representative_measurable hη V.gr).comp (measurable_const.prodMk measurable_id))
      (fun t => representative_abs_le_norm U.gr (x, t))
      (fun t => representative_abs_le_norm V.gr (x, t))
      (fun t => representative_sub_abs_le_norm U.gr V.gr (x, t)) hy)

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 step 2, L.305):
the explicit A_U coefficient obeys the source estimate E0 y + G x. -/
theorem coefficientA_slope_bound {e : Edges} {η ηe a b E₀ PiBound G : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hη : η ≤ ηe) {U : Input η}
    (hU : InBall PiBound G U) {x y : ℝ} (hx : x ∈ Icc 0 η) (hy : y ∈ Icc 0 η) :
    |coefficientA e ηe U (x, y) - a| ≤ E₀ * y + G * x := by
  have hi : |∫ t in (0 : ℝ)..x, representative U.gr (t, y)| ≤ G * x := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := x)
      (fun t _ => show ‖representative U.gr (t, y)‖ ≤ G by
        rw [Real.norm_eq_abs]
        exact (representative_abs_le_norm _ _).trans hU.1)
    simpa only [Real.norm_eq_abs, sub_zero, abs_of_nonneg hx.1] using hb
  have hs := edge_slope₂_bound he ⟨hy.1, hy.2.trans hη⟩
  have heq : coefficientA e ηe U (x, y) - a =
      (derivWithin e.r₂ (Icc 0 ηe) y - a) +
        ∫ t in (0 : ℝ)..x, representative U.gr (t, y) := by unfold coefficientA; ring
  rw [heq]
  exact (abs_add_le _ _).trans (add_le_add hs hi)

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 step 2, L.305):
the explicit B_U coefficient obeys the source estimate E0 x + G y. -/
theorem coefficientB_slope_bound {e : Edges} {η ηe a b E₀ PiBound G : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hη : η ≤ ηe) {U : Input η}
    (hU : InBall PiBound G U) {x y : ℝ} (hx : x ∈ Icc 0 η) (hy : y ∈ Icc 0 η) :
    |coefficientB e ηe U (x, y) - b| ≤ E₀ * x + G * y := by
  have hi : |∫ t in (0 : ℝ)..y, representative U.gr (x, t)| ≤ G * y := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := y)
      (fun t _ => show ‖representative U.gr (x, t)‖ ≤ G by
        rw [Real.norm_eq_abs]
        exact (representative_abs_le_norm _ _).trans hU.1)
    simpa only [Real.norm_eq_abs, sub_zero, abs_of_nonneg hy.1] using hb
  have hs := edge_slope₁_bound he ⟨hx.1, hx.2.trans hη⟩
  have heq : coefficientB e ηe U (x, y) - b =
      (derivWithin e.r₁ (Icc 0 ηe) x - b) +
        ∫ t in (0 : ℝ)..y, representative U.gr (x, t) := by unfold coefficientB; ring
  rw [heq]
  exact (abs_add_le _ _).trans (add_le_add hs hi)

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 step 2, L.305):
the source smallness condition gives the exact 1/50 slope bounds for the
explicit integral coefficients, with no equation assumed for the input. -/
theorem gtAxcLipschitz_coefficient_bounds {e : Edges} {η ηe a b E₀ PiBound G : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hη : η ≤ ηe) {U : Input η}
    (hU : InBall PiBound G U) (hsmall : (E₀ + G) * η ≤ (1 / 50) * min a b)
    {x y : ℝ} (hx : x ∈ Icc 0 η) (hy : y ∈ Icc 0 η) :
    |coefficientA e ηe U (x, y) - a| ≤ (1 / 50) * a ∧
      |coefficientB e ηe U (x, y) - b| ≤ (1 / 50) * b := by
  have hE : 0 ≤ E₀ := by linarith [he.bound_one]
  have hG : 0 ≤ G := (norm_nonneg U.gr).trans hU.1
  have hA := coefficientA_slope_bound he hη hU hx hy
  have hB := coefficientB_slope_bound he hη hU hx hy
  have h1 := mul_le_mul_of_nonneg_left hx.2 hE
  have h2 := mul_le_mul_of_nonneg_left hy.2 hE
  have h3 := mul_le_mul_of_nonneg_left hx.2 hG
  have h4 := mul_le_mul_of_nonneg_left hy.2 hG
  constructor <;> nlinarith [min_le_left a b, min_le_right a b]

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 step 2, L.305):
the reconstructed omega is uniformly bounded by 3 E0 + G eta^2. -/
theorem reconstructedOmega_abs_bound {e : Edges} {η ηe a b E₀ PiBound G : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hη : η ≤ ηe) {U : Input η}
    (hU : InBall PiBound G U) {x y : ℝ} (hx : x ∈ Icc 0 η) (hy : y ∈ Icc 0 η) :
    |reconstructedOmega e U (x, y)| ≤ 3 * E₀ + G * η ^ 2 := by
  have h0 : 0 ≤ η := hx.1.trans hx.2
  have hG : 0 ≤ G := (norm_nonneg U.gr).trans hU.1
  have hxy : x * y ≤ η ^ 2 := by nlinarith [mul_le_mul hx.2 hy.2 hy.1 h0]
  have hi := rectangleIntegral_abs_le hx.1 hy.1
    (fun z => (representative_abs_le_norm U.gω z).trans hU.2.1)
  have hω₁ := he.omega₁_bound x ⟨hx.1, hx.2.trans hη⟩
  have hω₂ := he.omega₂_bound y ⟨hy.1, hy.2.trans hη⟩
  have hω₀ := he.omega₁_bound 0 ⟨le_rfl, he.eta_pos.le⟩
  have h := abs_add_le (e.ω₁ x + e.ω₂ y - e.ω₁ 0)
    (rectangleIntegral (representative U.gω) (x, y))
  have h' : |e.ω₁ x + e.ω₂ y - e.ω₁ 0| ≤ |e.ω₁ x + e.ω₂ y| + |e.ω₁ 0| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (e.ω₁ x + e.ω₂ y) (-e.ω₁ 0)
  have h'' := abs_add_le (e.ω₁ x) (e.ω₂ y)
  have hb := mul_le_mul_of_nonneg_right hxy hG
  change |e.ω₁ x + e.ω₂ y - e.ω₁ 0 + rectangleIntegral (representative U.gω) (x, y)| ≤ _
  nlinarith

end CriticalCollapse.AxcLip
