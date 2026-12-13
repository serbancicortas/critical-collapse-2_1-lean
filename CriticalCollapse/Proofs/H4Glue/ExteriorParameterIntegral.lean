module

public import CriticalCollapse.Proofs.H4Glue.ExteriorDifferentiation
public import CriticalCollapse.Proofs.H4Glue.ExteriorBound

@[expose] public section
namespace CriticalCollapse.H4Glue
open Set MeasureTheory Filter Topology

/-- Graph node H4-EXT (H4-CHECK L240–243): the improper integral
of the second source jet has a continuous within-interval parameter
derivative equal to the integral of the third source jet. The integrable
power weights and continuity derive all measurability assumptions;
the closed parameter interval includes V=0. -/
theorem h4Ext_parameter_integral {u a b p2 p3 C D : ℝ}
    {q2 q3 : ℝ → ℝ → ℝ}
    (hu : u < 0) (hp2 : -1 < p2) (hp3 : -1 < p3)
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hq2 : ContinuousOn (fun p : ℝ × ℝ => q2 p.1 p.2) (Ico u 0 ×ˢ Icc a b))
    (hq3 : ContinuousOn (fun p : ℝ × ℝ => q3 p.1 p.2) (Ico u 0 ×ˢ Icc a b))
    (hderiv : ∀ t ∈ Ico u 0, ∀ v ∈ Icc a b,
      HasDerivWithinAt (q2 t) (q3 t v) (Icc a b) v)
    (hbound2 : ∀ t ∈ Ico u 0, ∀ v ∈ Icc a b, |q2 t v| ≤ D*|t|^p2)
    (hbound3 : ∀ t ∈ Ico u 0, ∀ v ∈ Icc a b, |q3 t v| ≤ C*|t|^p3) :
    ContinuousOn (fun v => ∫ t in u..0, q3 t v) (Icc a b) ∧
    (∀ v ∈ Icc a b,
      HasDerivWithinAt (fun v => ∫ t in u..0, q2 t v)
        (∫ t in u..0, q3 t v) (Icc a b) v) ∧
    (∀ v ∈ Icc a b, |∫ t in u..0, q3 t v| ≤ C/(p3+1)*|u|^(p3+1)) := by
  let T := Ioc 0 (-u)
  let μ := volume.restrict T
  have hU : 0 ≤ -u := (neg_pos.mpr hu).le
  have hm : ∀ x ∈ T, -x ∈ Ico u 0 := by
    intro x hx
    exact ⟨by linarith only [hx.2],neg_neg_of_pos hx.1⟩
  have hc2 (v : ℝ) (hv : v ∈ Icc a b) : ContinuousOn (fun t => q2 t v) (Ico u 0) :=
    hq2.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ ht => ⟨ht,hv⟩)
  have hc3 (v : ℝ) (hv : v ∈ Icc a b) : ContinuousOn (fun t => q3 t v) (Ico u 0) :=
    hq3.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ ht => ⟨ht,hv⟩)
  have hi2 (v : ℝ) (hv : v ∈ Icc a b) : Integrable (fun t => q2 (-t) v) μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hU).mp
      (h4Ext_integral_bound hu hp2 hD (hc2 v hv) (fun t ht => hbound2 t ht v hv)).1
  have hi3 (v : ℝ) (hv : v ∈ Icc a b) : Integrable (fun t => q3 (-t) v) μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hU).mp
      (h4Ext_integral_bound hu hp3 hC (hc3 v hv) (fun t ht => hbound3 t ht v hv)).1
  have hB : Integrable (fun t : ℝ => C*t^p3) μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hU).mp
      ((intervalIntegral.intervalIntegrable_rpow' hp3).const_mul C)
  have hcong (q : ℝ → ℝ → ℝ) (v : ℝ) :
      (∫ t, q (-t) v ∂μ) = ∫ t in u..0, q t v := by
    rw [← intervalIntegral.integral_of_le hU,
      intervalIntegral.integral_comp_neg (f := fun t => q t v)]
    simp only [neg_neg,neg_zero]
  have hcont : ContinuousOn (fun v => ∫ t, q3 (-t) v ∂μ) (Icc a b) := by
    intro v hv
    apply tendsto_integral_filter_of_dominated_convergence (fun t : ℝ => C*t^p3)
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact (hi3 z hz).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with z hz
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      simpa only [Real.norm_eq_abs,abs_neg,abs_of_pos ht.1] using hbound3 (-t) (hm t ht) z hz
    · exact hB
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact hq3.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun z hz => ⟨hm t ht,hz⟩) v hv
  refine ⟨hcont.congr (fun v _ => (hcong q3 v).symm),?_,?_⟩
  · intro v hv
    have hdiff := h4Ext_integral_hasDerivWithinAt hv hi2
      (μ := μ) (F := fun z t => q2 (-t) z) (F' := fun z t => q3 (-t) z)
      (B := fun t : ℝ => C*t^p3) ?_ hB ?_
    · simpa only [hcong] using hdiff
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact hderiv (-t) (hm t ht)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      intro z hz
      simpa only [abs_neg,abs_of_pos ht.1] using hbound3 (-t) (hm t ht) z hz
  · intro v hv
    exact (h4Ext_integral_bound hu hp3 hC (hc3 v hv) (fun t ht => hbound3 t ht v hv)).2

end CriticalCollapse.H4Glue
