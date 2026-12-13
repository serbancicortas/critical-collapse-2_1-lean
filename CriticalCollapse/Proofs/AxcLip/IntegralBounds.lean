module

public import CriticalCollapse.Proofs.AxcLip.Carriers
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

namespace CriticalCollapse.AxcLip

open Set MeasureTheory AxcK3Verified

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 L.292,L.299):
a punctured bounded continuous field has the landed source-field predicate. -/
theorem representative_sourceField {η : ℝ} (f : Field η) :
    IsSourceTransportField η (representative f) := by
  refine ⟨continuousOn_iff_continuous_domRestrict.mpr ?_,
    ‖f‖, fun z _ => representative_abs_le_norm f z⟩
  have he : (quadrant η \ {(0, 0)}).domRestrict (representative f) = f := by
    funext z
    have hz : (z : ℝ × ℝ) ∈ quadrant η ∧ (z : ℝ × ℝ) ≠ (0, 0) := z.property
    dsimp only [Set.domRestrict]
    unfold representative
    rw [dite_eq_left hz]
    exact congrArg f (Subtype.ext rfl)
  rw [he]
  exact f.continuous

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 L.299):
the zero representative of a punctured field is globally Borel measurable. -/
theorem representative_measurable {η : ℝ} (hη : 0 ≤ η) (f : Field η) :
    Measurable (representative f) := by
  have hm := (sourceField_isTransportField hη (representative_sourceField f)).1
  have he : (quadrant η).indicator (representative f) = representative f := by
    classical
    funext z
    by_cases hz : z ∈ quadrant η
    · simp [hz]
    · simp [hz, representative]
  rwa [he] at hm

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 step 4, L.309):
a bounded measurable line integrand is interval integrable. -/
theorem bounded_intervalIntegrable {g : ℝ → ℝ} {M a b : ℝ}
    (hg : Measurable g) (hM : ∀ t, |g t| ≤ M) :
    IntervalIntegrable g volume a b := by
  apply (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => M) volume a b).mono_fun'
    hg.aestronglyMeasurable.restrict
  exact Filter.Eventually.of_forall fun t => by simpa only [Real.norm_eq_abs] using hM t

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 step 4, L.309):
the rectangular integral of a uniformly bounded field is bounded by its area. -/
theorem rectangleIntegral_abs_le {g : ℝ × ℝ → ℝ} {M x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hM : ∀ z, |g z| ≤ M) :
    |rectangleIntegral g (x, y)| ≤ x * y * M := by
  have hi : ∀ s : ℝ, |∫ t in (0 : ℝ)..y, g (s, t)| ≤ M * y := by
    intro s
    simpa only [Real.norm_eq_abs, sub_zero, abs_of_nonneg hy] using
      (intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := y)
        (fun t _ => show ‖g (s, t)‖ ≤ M by simpa only [Real.norm_eq_abs] using hM (s, t)))
  have ho := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := x)
    (fun s _ => show ‖∫ t in (0 : ℝ)..y, g (s, t)‖ ≤ M * y by
      simpa only [Real.norm_eq_abs] using hi s)
  simpa only [rectangleIntegral, Real.norm_eq_abs, sub_zero, abs_of_nonneg hx,
    mul_assoc, mul_comm, mul_left_comm] using ho

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 step 4, L.309):
the rectangular integral is linear on bounded measurable fields, including
fields that have no limit at the corner. -/
theorem rectangleIntegral_sub {g h : ℝ × ℝ → ℝ} {M N x y : ℝ}
    (hg : Measurable g) (hh : Measurable h)
    (hM : ∀ z, |g z| ≤ M) (hN : ∀ z, |h z| ≤ N)
    (_hx : 0 ≤ x) (hy : 0 ≤ y) :
    rectangleIntegral (fun z => g z - h z) (x, y) =
      rectangleIntegral g (x, y) - rectangleIntegral h (x, y) := by
  have gi : ∀ s : ℝ, IntervalIntegrable (fun t => g (s, t)) volume 0 y :=
    fun s => bounded_intervalIntegrable
      (hg.comp (measurable_const.prodMk measurable_id)) (fun t => hM (s, t))
  have hi : ∀ s : ℝ, IntervalIntegrable (fun t => h (s, t)) volume 0 y :=
    fun s => bounded_intervalIntegrable
      (hh.comp (measurable_const.prodMk measurable_id)) (fun t => hN (s, t))
  have gm : Measurable (fun s : ℝ => ∫ t in (0 : ℝ)..y, g (s, t)) := by
    simp only [intervalIntegral.integral_of_le hy]
    exact (hg.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc 0 y))).measurable
  have hm : Measurable (fun s : ℝ => ∫ t in (0 : ℝ)..y, h (s, t)) := by
    simp only [intervalIntegral.integral_of_le hy]
    exact (hh.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc 0 y))).measurable
  have go : IntervalIntegrable (fun s => ∫ t in (0 : ℝ)..y, g (s, t)) volume 0 x :=
    bounded_intervalIntegrable gm (fun s => by
      simpa only [Real.norm_eq_abs, sub_zero, abs_of_nonneg hy] using
        (intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := y) (fun t _ =>
          show ‖g (s, t)‖ ≤ M by simpa only [Real.norm_eq_abs] using hM (s, t))))
  have ho : IntervalIntegrable (fun s => ∫ t in (0 : ℝ)..y, h (s, t)) volume 0 x :=
    bounded_intervalIntegrable hm (fun s => by
      simpa only [Real.norm_eq_abs, sub_zero, abs_of_nonneg hy] using
        (intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := y) (fun t _ =>
          show ‖h (s, t)‖ ≤ N by simpa only [Real.norm_eq_abs] using hN (s, t))))
  unfold rectangleIntegral
  simp_rw [intervalIntegral.integral_sub (gi _) (hi _)]
  exact intervalIntegral.integral_sub go ho

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 step 4, L.309):
the actual reconstructed radius satisfies the sharp area-distance estimate. -/
theorem reconstructedR_sub_le {η : ℝ} (hη : 0 ≤ η) (e : Edges) (U V : Input η)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |reconstructedR e U (x, y) - reconstructedR e V (x, y)| ≤
      x * y * ‖U.gr - V.gr‖ := by
  have he := rectangleIntegral_sub (representative_measurable hη U.gr)
    (representative_measurable hη V.gr) (representative_abs_le_norm U.gr)
    (representative_abs_le_norm V.gr) hx hy
  have h := rectangleIntegral_abs_le hx hy (representative_sub_abs_le_norm U.gr V.gr)
  rw [he] at h
  simpa only [reconstructedR, add_sub_add_left_eq_sub] using h

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 step 4, L.309):
the actual reconstructed omega satisfies the sharp area-distance estimate. -/
theorem reconstructedOmega_sub_le {η : ℝ} (hη : 0 ≤ η) (e : Edges) (U V : Input η)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |reconstructedOmega e U (x, y) - reconstructedOmega e V (x, y)| ≤
      x * y * ‖U.gω - V.gω‖ := by
  have he := rectangleIntegral_sub (representative_measurable hη U.gω)
    (representative_measurable hη V.gω) (representative_abs_le_norm U.gω)
    (representative_abs_le_norm V.gω) hx hy
  have h := rectangleIntegral_abs_le hx hy (representative_sub_abs_le_norm U.gω V.gω)
  rw [he] at h
  simpa only [reconstructedOmega, add_sub_add_left_eq_sub] using h

end CriticalCollapse.AxcLip
