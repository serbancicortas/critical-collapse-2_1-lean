module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.H4Glue
open Set MeasureTheory intervalIntegral

/-- Graph node H4-EXT, dominated improper integral bound
(H4-CHECK L237–243): a continuous source up to the open u=0 endpoint,
with the printed integrable power bound, has the exact integrated
weight. Its value at u=0 is immaterial. The source uses p=4c^2+7/2. -/
theorem h4Ext_integral_bound {u p C : ℝ} {q : ℝ → ℝ}
    (hu : u < 0) (hp : -1 < p) (hC : 0 ≤ C)
    (hq : ContinuousOn q (Ico u 0))
    (hbound : ∀ x ∈ Ico u 0, |q x| ≤ C*|x|^p) :
    IntervalIntegrable (fun x => q (-x)) volume 0 (-u) ∧
    |∫ x in u..0, q x| ≤ C/(p+1)*|u|^(p+1) := by
  have hU : 0 < -u := neg_pos.mpr hu
  have hm : MapsTo (fun x : ℝ => -x) (Ioc 0 (-u)) (Ico u 0) := by
    intro x hx
    exact ⟨by linarith only [hx.2],neg_neg_of_pos hx.1⟩
  have hmeas : AEStronglyMeasurable (fun x => q (-x)) (volume.restrict (Ioc 0 (-u))) := (hq.comp continuous_neg.continuousOn hm).aestronglyMeasurable measurableSet_Ioc
  have hpower : IntervalIntegrable (fun x : ℝ => x^p) volume 0 (-u) :=
    intervalIntegrable_rpow' hp
  have hmajor : IntervalIntegrable (fun x : ℝ => C*x^p) volume 0 (-u) := hpower.const_mul C
  have hi : IntegrableOn (fun x => q (-x)) (Ioc 0 (-u)) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hU.le).mp hmajor |>.mono' hmeas
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    simpa only [Real.norm_eq_abs,abs_neg,abs_of_pos hx.1] using hbound (-x) (hm hx)
  have hqi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hU.le).mpr hi
  refine ⟨hqi,?_⟩
  have hcmp : (∫ x in 0..(-u), |q (-x)|) ≤ ∫ x in 0..(-u), C*x^p := by
    apply integral_mono_ae_restrict hU.le hqi.abs hmajor
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (volume.ae_ne (0:ℝ))] with x hx hx0
    have hxpos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
    simpa only [abs_neg,abs_of_pos hxpos] using hbound (-x) (hm ⟨hxpos,hx.2⟩)
  have hint : (∫ x in 0..(-u), C*x^p) = C/(p+1)*|u|^(p+1) := by
    rw [intervalIntegral.integral_const_mul,integral_rpow (Or.inl hp)]
    rw [Real.zero_rpow (by linarith only [hp] : p+1 ≠ 0),sub_zero,abs_of_neg hu]
    ring
  have hnorm := intervalIntegral.norm_integral_le_integral_norm
    (f := fun x => q (-x)) (μ := volume) hU.le
  simp only [Real.norm_eq_abs] at hnorm
  rw [intervalIntegral.integral_comp_neg] at hnorm
  simpa only [neg_zero,neg_neg] using hnorm.trans (hcmp.trans_eq hint)

end CriticalCollapse.H4Glue
