module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.H4Glue
open Set MeasureTheory Filter Topology

/-- Graph node H4-EXT, differentiation of the dominated integral
(H4-CHECK L240–243): differentiation under an integral on a closed
parameter interval uses only within-interval derivatives. In particular
this includes the one-sided derivative at V=0, with no extension to
negative exterior V. The source application uses measure du' on [u,0]
and bound C|u'|^{4c^2+7/2}. -/
theorem h4Ext_integral_hasDerivWithinAt {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {a b t0 : ℝ} {F F' : ℝ → α → ℝ} {B : α → ℝ}
    (ht0 : t0 ∈ Icc a b)
    (hF : ∀ t ∈ Icc a b, Integrable (F t) μ)
    (hD : ∀ᵐ x ∂μ, ∀ t ∈ Icc a b,
      HasDerivWithinAt (fun v => F v x) (F' t x) (Icc a b) t)
    (hB : Integrable B μ)
    (hbound : ∀ᵐ x ∂μ, ∀ t ∈ Icc a b, |F' t x| ≤ B x) :
    HasDerivWithinAt (fun t => ∫ x, F t x ∂μ) (∫ x, F' t0 x ∂μ) (Icc a b) t0 := by
  let L := 𝓝[Icc a b \ {t0}] t0
  have hmeas : ∀ᶠ t in L, AEStronglyMeasurable (fun x => slope (fun v => F v x) t0 t) μ := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [slope_def_field]
    simpa only [div_eq_mul_inv,Pi.sub_apply] using
      ((hF t ht.1).aestronglyMeasurable.sub (hF t0 ht0).aestronglyMeasurable).mul_const (t-t0)⁻¹
  have hdom : ∀ᶠ t in L, ∀ᵐ x ∂μ, ‖slope (fun v => F v x) t0 t‖ ≤ B x := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    filter_upwards [hD,hbound] with x hDx hbx
    have hh := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      hDx (fun v hv => by simpa only [Real.norm_eq_abs] using hbx v hv) ht0 ht.1
    rw [Real.norm_eq_abs,slope_def_field,abs_div]
    apply (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr (by simpa using ht.2)))).2
    simpa only [Real.norm_eq_abs] using hh
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun t => slope (fun v => F v x) t0 t) L (𝓝 (F' t0 x)) := by
    filter_upwards [hD] with x hx
    exact hasDerivWithinAt_iff_tendsto_slope.mp (hx t0 ht0)
  have hi := tendsto_integral_filter_of_dominated_convergence B hmeas hdom hB hlim
  apply hasDerivWithinAt_iff_tendsto_slope.mpr
  apply hi.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [slope_def_field]
  rw [integral_div,integral_sub (hF t ht.1) (hF t0 ht0)]

end CriticalCollapse.H4Glue
