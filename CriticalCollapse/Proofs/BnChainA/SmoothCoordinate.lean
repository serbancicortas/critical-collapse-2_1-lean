module

public import Mathlib
public import CriticalCollapse.Proofs.Model2.DiffeoOf

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology MeasureTheory
open scoped ContDiff

/-- BNC-01: smooth transition from the
identity chart to the exterior chart on [vStar,vStar/2]. -/
noncomputable def bnc01Transition (vStar v : ℝ) : ℝ :=
  Real.smoothTransition ((v-vStar)/(-vStar/2))

/-- BNC-01: interpolate the positive
chart derivatives before integrating, so the chosen coordinate has
no critical point in the transition interval. -/
noncomputable def bnc01Slope (vStar : ℝ) (V : ℝ → ℝ) (v : ℝ) : ℝ :=
  (1-bnc01Transition vStar v)+bnc01Transition vStar v*deriv V v

/-- BNC-01: the source interpolating h,
normalized to equal v at the lower end of the transition. -/
noncomputable def bnc01Coordinate (vStar : ℝ) (V : ℝ → ℝ) (v : ℝ) : ℝ :=
  vStar+∫ t in vStar..v, bnc01Slope vStar V t

/-- Graph node BNC-01, transition values and regularity
. The cutoff is fixed before epsilon. -/
theorem bnc01_transition_properties {vStar : ℝ} (hvStar : vStar < 0) :
    ContDiff ℝ ∞ (bnc01Transition vStar) ∧
    (∀ v, 0 ≤ bnc01Transition vStar v ∧ bnc01Transition vStar v ≤ 1) ∧
    (∀ v ≤ vStar, bnc01Transition vStar v=0) ∧
    (∀ v, vStar/2 ≤ v → bnc01Transition vStar v=1) := by
  have hd : 0 < -vStar/2 := by linarith
  refine ⟨Real.smoothTransition.contDiff.comp (by fun_prop),
    fun v => ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩,?_,?_⟩
  · intro v hv
    exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hv) hd.le)
  · intro v hv
    apply Real.smoothTransition.one_of_one_le
    exact (one_le_div hd).mpr (by linarith)

/-- Graph node BNC-01, positive smooth interpolated Jacobian
. Positivity is proved from the actual
exterior chart derivative and is not imposed on the chosen h. -/
theorem bnc01_slope_properties {vStar : ℝ} (hvStar : vStar < 0)
    {V : ℝ → ℝ} (hV : ContDiffOn ℝ ∞ V (Iio 0))
    (hVp : ∀ v < 0, 0 < deriv V v) :
    ContDiffOn ℝ ∞ (bnc01Slope vStar V) (Iio 0) ∧
    (∀ v < 0, 0 < bnc01Slope vStar V v) ∧
    (∀ v ≤ vStar, bnc01Slope vStar V v=1) ∧
    (∀ v, vStar/2 ≤ v → bnc01Slope vStar V v=deriv V v) := by
  obtain ⟨hc,hb,hlo,hhi⟩ := bnc01_transition_properties hvStar
  have hder : ContDiffOn ℝ ∞ (deriv V) (Iio 0) :=
    hV.deriv_of_isOpen isOpen_Iio (by simp)
  refine ⟨(contDiffOn_const.sub hc.contDiffOn).add (hc.contDiffOn.mul hder),?_,?_,?_⟩
  · intro v hv
    dsimp only [bnc01Slope]
    by_cases ht : bnc01Transition vStar v=1
    · simpa only [ht,sub_self,zero_add,one_mul] using hVp v hv
    · exact add_pos_of_pos_of_nonneg (sub_pos.mpr (lt_of_le_of_ne (hb v).2 ht))
        (mul_nonneg (hb v).1 (hVp v hv).le)
  · intro v hv
    simp only [bnc01Slope,hlo v hv,sub_zero,zero_mul,add_zero]
  · intro v hv
    simp only [bnc01Slope,hhi v hv,sub_self,one_mul,zero_add]

/-- Graph node BNC-01, derivative of the constructed coordinate
. The primitive is differentiated on the
open negative interval; closed-interval restrictions use this derivative. -/
theorem bnc01_coordinate_hasDerivAt {vStar : ℝ} (hvStar : vStar < 0)
    {V : ℝ → ℝ} (hV : ContDiffOn ℝ ∞ V (Iio 0))
    (hVp : ∀ v < 0, 0 < deriv V v) {v : ℝ} (hv : v < 0) :
    HasDerivAt (bnc01Coordinate vStar V) (bnc01Slope vStar V v) v := by
  have hc := (bnc01_slope_properties hvStar hV hVp).1.continuousOn
  have hsub : uIcc vStar v ⊆ Iio (0:ℝ) := by
    intro t ht
    exact lt_of_le_of_lt ht.2 (max_lt hvStar hv)
  have hd := intervalIntegral.integral_hasDerivAt_right
    (hc.mono hsub).intervalIntegrable
    (hc.stronglyMeasurableAtFilter isOpen_Iio v hv)
    (hc.continuousAt (isOpen_Iio.mem_nhds hv))
  convert (hasDerivAt_const v vStar).add hd using 1
  · funext x
    rfl
  · simp

/-- Graph node BNC-01, the chosen coordinate is smooth and strictly
increasing. No inverse-function premise is
assumed for the interpolating coordinate. -/
theorem bnc01_coordinate_smooth {vStar : ℝ} (hvStar : vStar < 0)
    {V : ℝ → ℝ} (hV : ContDiffOn ℝ ∞ V (Iio 0))
    (hVp : ∀ v < 0, 0 < deriv V v) :
    ContDiffOn ℝ ∞ (bnc01Coordinate vStar V) (Iio 0) ∧
    StrictMonoOn (bnc01Coordinate vStar V) (Iio 0) ∧
    ∀ v < 0, 0 < deriv (bnc01Coordinate vStar V) v := by
  have hd := fun v (hv : v ∈ Iio (0:ℝ)) =>
    bnc01_coordinate_hasDerivAt hvStar hV hVp hv
  have hc : ContDiffOn ℝ ∞ (bnc01Coordinate vStar V) (Iio 0) := by
    apply (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Iio).mpr
    refine ⟨fun v hv => (hd v hv).differentiableAt.differentiableWithinAt,?_⟩
    exact (bnc01_slope_properties hvStar hV hVp).1.congr
      (fun v hv => (hd v hv).deriv)
  have hp : ∀ v < 0, 0 < deriv (bnc01Coordinate vStar V) v := by
    intro v hv
    rw [(hd v hv).deriv]
    exact (bnc01_slope_properties hvStar hV hVp).2.1 v hv
  exact ⟨hc,strictMonoOn_of_deriv_pos (convex_Iio 0) hc.continuousOn
    (fun v hv => hp v (show v ∈ Iio (0:ℝ) from interior_subset hv)),hp⟩

/-- Graph node BNC-01, exact identity on the centre side
. -/
theorem bnc01_coordinate_eq_identity {vStar : ℝ} (hvStar : vStar < 0)
    {V : ℝ → ℝ} (hV : ContDiffOn ℝ ∞ V (Iio 0))
    (hVp : ∀ v < 0, 0 < deriv V v) {v : ℝ} (hv : v ≤ vStar) :
    bnc01Coordinate vStar V v=v := by
  unfold bnc01Coordinate
  have he : (∫ t in vStar..v, bnc01Slope vStar V t) = ∫ t in vStar..v, (1:ℝ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    exact (bnc01_slope_properties hvStar hV hVp).2.2.1 t
      (ht.2.trans (max_le le_rfl hv))
  rw [he,intervalIntegral.integral_const]
  simp only [smul_eq_mul,mul_one]
  ring

/-- Graph node BNC-01, exact exterior translation and its chosen
constant. The integral construction supplies
kappa, rather than requiring a preassigned matching constant. -/
theorem bnc01_coordinate_eq_exterior {vStar : ℝ} (hvStar : vStar < 0)
    {V : ℝ → ℝ} (hV : ContDiffOn ℝ ∞ V (Iio 0))
    (hVp : ∀ v < 0, 0 < deriv V v) :
    ∀ v ∈ Ico (vStar/2) 0, bnc01Coordinate vStar V v =
      V v+(bnc01Coordinate vStar V (vStar/2)-V (vStar/2)) := by
  have ha : vStar/2 < 0 := by linarith
  have hdiff (v : ℝ) (hv : v < 0) :=
    (hV.differentiableOn (by simp) v hv).differentiableAt (isOpen_Iio.mem_nhds hv)
  intro v hv
  have hsub : uIcc (vStar/2) v ⊆ Iio (0:ℝ) := by
    rw [uIcc_of_le hv.1]
    exact fun t ht => ht.2.trans_lt hv.2
  have hs := (bnc01_slope_properties hvStar hV hVp).1.continuousOn
  have hi : IntervalIntegrable (bnc01Slope vStar V) volume (vStar/2) v :=
    (hs.mono hsub).intervalIntegrable
  have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => bnc01_coordinate_hasDerivAt hvStar hV hVp (hsub ht)) hi
  have he : (∫ t in (vStar/2)..v, bnc01Slope vStar V t) =
      ∫ t in (vStar/2)..v, deriv V t := by
    apply intervalIntegral.integral_congr
    intro t ht
    exact (bnc01_slope_properties hvStar hV hVp).2.2.2 t
      ((le_min le_rfl hv.1).trans ht.1)
  have hdV := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => (hdiff t (hsub ht)).hasDerivAt)
    ((hV.deriv_of_isOpen (m := ∞) isOpen_Iio (by simp)).continuousOn.mono hsub).intervalIntegrable
  rw [he,hdV] at hd
  linarith

end CriticalCollapse.BnChainA
