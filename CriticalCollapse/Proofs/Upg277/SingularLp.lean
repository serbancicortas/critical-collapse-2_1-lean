module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.Upg277
open Set MeasureTheory
open scoped ENNReal

/-- Graph nodes H4-GLUE and H4-AREA, singular kernel integrability
: an absolute power with exponent greater
than minus one is integrable across the matching point zero. -/
theorem h4Glue_abs_rpow_integrable {a b q : ℝ} (ha : a < 0) (hb : 0 < b)
    (hq : -1 < q) : IntegrableOn (fun x : ℝ => |x|^q) (Icc a b) := by
  have hpos (c : ℝ) (hc : 0 ≤ c) :
      IntervalIntegrable (fun x : ℝ => |x|^q) volume 0 c := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hc).mpr
    apply ((intervalIntegrable_iff_integrableOn_Icc_of_le hc).mp
      (intervalIntegral.intervalIntegrable_rpow' hq)).congr_fun
      (fun x hx => by rw [abs_of_nonneg hx.1]) measurableSet_Icc
  have hneg : IntervalIntegrable (fun x : ℝ => |x|^q) volume a 0 := by
    have hh := ((IntervalIntegrable.iff_comp_neg (f := fun x : ℝ => |x|^q)).mp (hpos (-a) (by linarith))).symm
    simpa only [neg_zero,neg_neg,abs_neg] using hh
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le (ha.trans hb).le).mp
    (hneg.trans (hpos b hb.le))

/-- Graph nodes H4-GLUE and H4-AREA, sharp n=4 power threshold
: the source singular fourth-jet majorant
belongs to L^p for every positive p<23/9, including p=2. -/
theorem h4Glue_singular_memLp {a b p : ℝ} (ha : a < 0) (hb : 0 < b)
    (hp : 0 < p) (hpmax : p < 23/9) :
    MemLp (fun x : ℝ => |x|^(-(9/23:ℝ))) (ENNReal.ofReal p) (volume.restrict (Icc a b)) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hm : AEStronglyMeasurable (fun x : ℝ => |x|^(-(9/23:ℝ)))
      (volume.restrict (Icc a b)) := (measurable_abs.pow_const _).aestronglyMeasurable
  apply (memLp_norm_rpow_iff (p := ENNReal.ofReal p) (q := ENNReal.ofReal p) hm hp0 ENNReal.ofReal_ne_top).mp
  rw [ENNReal.div_self hp0 ENNReal.ofReal_ne_top,memLp_one_iff_integrable]
  have hq : -1 < (-(9/23:ℝ))*p := by linarith
  have he : (fun x : ℝ => ‖|x|^(-(9/23:ℝ))‖^(ENNReal.ofReal p).toReal) =
      (fun x : ℝ => |x|^((-(9/23:ℝ))*p)) := by
    funext x
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      ENNReal.toReal_ofReal hp.le,← Real.rpow_mul (abs_nonneg _)]
  rw [he]
  exact h4Glue_abs_rpow_integrable ha hb hq

/-- Graph nodes H4-GLUE and H4-AREA, n=4 fourth-jet integrability
: the actual source majorant transfers L^p
to every measurable fourth jet satisfying it off the matching point.
The bound and its coefficient may depend on epsilon. -/
theorem h4Glue_fourth_memLp_of_bound {a b p C : ℝ} {g : ℝ → ℝ}
    (ha : a < 0) (hb : 0 < b) (hp : 0 < p) (hpmax : p < 23/9)
    (hC : 0 ≤ C) (hg : AEStronglyMeasurable g (volume.restrict (Icc a b)))
    (hbound : ∀ x ∈ Icc a b, x ≠ 0 → |g x| ≤ C*(1+|x|^(-(9/23:ℝ)))) :
    MemLp g (ENNReal.ofReal p) (volume.restrict (Icc a b)) := by
  have hmajor := ((memLp_const (1:ℝ) : MemLp (fun _ : ℝ => (1:ℝ)) (ENNReal.ofReal p)
    (volume.restrict (Icc a b))).add (h4Glue_singular_memLp ha hb hp hpmax)).const_mul C
  apply hmajor.of_le hg
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    (ae_restrict_of_ae (show ∀ᵐ x ∂volume, x ≠ (0:ℝ) from by rw [ae_iff]; simp))] with x hx hx0
  change ‖g x‖ ≤ ‖C*(1+|x|^(-(9/23:ℝ)))‖
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hC (by positivity))]
  exact hbound x hx hx0

end CriticalCollapse.Upg277
