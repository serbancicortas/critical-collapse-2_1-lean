module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.C3Fwd

-- Bounds for the improper exterior integral.
section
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
end

-- Vanishing of the exterior endpoint trace.
section
open Set MeasureTheory Filter Topology

/-- Graph node H4-EXT (H4-CHECK L237–239): the positive power
bound for the second transport jet forces its trace at u=0 to vanish.
Its arbitrary value at u=0 is irrelevant to this one-sided limit. -/
theorem h4Ext_vanishing_of_power {u C p : ℝ} {G : ℝ → ℝ}
    (hu : u < 0) (hp : 0 < p)
    (hbound : ∀ x ∈ Ico u 0, |G x| ≤ C*|x|^p) :
    Tendsto G (𝓝[<] 0) (𝓝 0) := by
  have hb : ∀ᶠ x in 𝓝[<] (0:ℝ), |G x| ≤ C*|x|^p := by
    filter_upwards [Ioo_mem_nhdsLT hu] with x hx
    exact hbound x ⟨hx.1.le,hx.2⟩
  have hx : Tendsto (fun x : ℝ => |x|) (𝓝[<] 0) (𝓝 0) := by
    have hi : Tendsto (fun x : ℝ => x) (𝓝[<] (0:ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [abs_zero] using hi.abs
  have hh : Tendsto (fun x : ℝ => |x|^p) (𝓝[<] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow hp.ne'] using hx.rpow_const (Or.inr hp.le)
  apply squeeze_zero_norm'
  · simpa only [Real.norm_eq_abs] using hb
  · simpa only [mul_zero] using tendsto_const_nhds.mul hh

/-- Graph node H4-EXT (H4-CHECK L237–240): integrate the second
transport identity back from its vanishing trace at u=0. Continuity and
the integrable source power bound suffice at the open endpoint. -/
theorem h4Ext_integral_from_endpoint {u C D p t : ℝ} {G q : ℝ → ℝ}
    (hu : u < 0) (hp : -1 < p) (ht : 0 < t) (hC : 0 ≤ C)
    (hG : ContinuousOn G (Ico u 0)) (hq : ContinuousOn q (Ico u 0))
    (htransport : ∀ x ∈ Ico u 0, HasDerivWithinAt G (-q x) (Ico u 0) x)
    (hGbound : ∀ x ∈ Ico u 0, |G x| ≤ D*|x|^t)
    (hqbound : ∀ x ∈ Ico u 0, |q x| ≤ C*|x|^p) :
    G u = ∫ x in u..0, q x := by
  have hvanish := h4Ext_vanishing_of_power hu ht hGbound
  have hqi := (h4Ext_integral_bound hu hp hC hq hqbound).1
  have hqi' : IntervalIntegrable q volume u 0 := by
    have hh := (IntervalIntegrable.iff_comp_neg).mp hqi
    simpa only [neg_neg,neg_zero] using hh.symm
  have hd : ∀ x ∈ Ioo u 0, HasDerivAt G (-q x) x := by
    intro x hx
    exact (htransport x ⟨hx.1.le,hx.2⟩).hasDerivAt
      (mem_of_superset (Ioo_mem_nhds hx.1 hx.2) Ioo_subset_Ico_self)
  have hstart : Tendsto G (𝓝[>] u) (𝓝 (G u)) := by
    apply (hG u ⟨le_rfl,hu⟩).mono_left
    apply nhdsWithin_le_of_mem
    have hh : Iio (0:ℝ) ∈ 𝓝[>] u := mem_inf_of_left (Iio_mem_nhds hu)
    filter_upwards [self_mem_nhdsWithin,hh] with x hx hx0
    exact ⟨hx.le,hx0⟩
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hu hd hqi'.neg hstart hvanish
  rw [intervalIntegral.integral_neg] at hh
  linarith only [hh]
end

-- Differentiation of the dominated exterior integral.
section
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
end

-- Within-interval derivatives of the exterior integral.
section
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
end

-- Joint continuity of the exterior integral.
section
open Set MeasureTheory Filter Topology

/-- Graph node H4-EXT (H4-CHECK L242–243): the dominated improper
source integral is jointly continuous in the moving lower endpoint u
and the closed parameter V, including V=0. The source is only required
to be continuous for u<0 and to have the printed integrable power bound. -/
theorem h4Ext_joint_integral_continuous {uin a b p C : ℝ} {q : ℝ × ℝ → ℝ}
    (huin : uin < 0) (hp : -1 < p) (hC : 0 ≤ C)
    (hq : ContinuousOn q (Ico uin 0 ×ˢ Icc a b))
    (hb : ∀ t ∈ Ico uin 0, ∀ v ∈ Icc a b, |q (t,v)| ≤ C*|t|^p) :
    ContinuousOn (fun z : ℝ × ℝ => ∫ t in z.1..0, q (t,z.2))
      (Ico uin 0 ×ˢ Icc a b) := by
  let S := Ico uin 0 ×ˢ Icc a b
  let μ := volume.restrict (Ico uin 0)
  let F := fun z : ℝ × ℝ => (Ici z.1).indicator (fun t => q (t,z.2))
  have hpow : IntervalIntegrable (fun t : ℝ => (-t)^p) volume uin 0 := by
    have hi : IntervalIntegrable (fun t : ℝ => t^p) volume 0 (-uin) :=
      intervalIntegral.intervalIntegrable_rpow' hp
    have hh := (IntervalIntegrable.iff_comp_neg).mp hi
    simpa only [neg_zero,neg_neg] using hh.symm
  have hB : Integrable (fun t : ℝ => C*(-t)^p) μ :=
    (intervalIntegrable_iff_integrableOn_Ico_of_le huin.le).mp (hpow.const_mul C)
  have hi (v : ℝ) (hv : v ∈ Icc a b) : Integrable (fun t => q (t,v)) μ := by
    apply hB.mono'
    · exact (hq.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ ht => ⟨ht,hv⟩)).aestronglyMeasurable measurableSet_Ico
    · filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
      simpa only [Real.norm_eq_abs,abs_of_neg ht.2] using hb t ht v hv
  have hEq (z : ℝ × ℝ) (hz : z ∈ S) :
      (∫ t, F z t ∂μ) = ∫ t in z.1..0, q (t,z.2) := by
    change (∫ t in Ico uin 0, (Ici z.1).indicator (fun t => q (t,z.2)) t) = _
    rw [setIntegral_indicator measurableSet_Ici]
    have hs : Ico uin 0 ∩ Ici z.1 = Ico z.1 0 := by
      ext t
      exact ⟨fun ht => ⟨ht.2,ht.1.2⟩,fun ht => ⟨⟨hz.1.1.trans ht.1,ht.2⟩,ht.1⟩⟩
    rw [hs,integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le hz.1.2.le]
  have hc : ContinuousOn (fun z => ∫ t, F z t ∂μ) S := by
    intro z hz
    apply tendsto_integral_filter_of_dominated_convergence (fun t : ℝ => C*(-t)^p)
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact ((hi y.2 hy.2).indicator measurableSet_Ici).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with y hy
      filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
      by_cases hty : y.1 ≤ t
      · simp only [F,indicator_of_mem (show t ∈ Ici y.1 from hty),Real.norm_eq_abs]
        simpa only [abs_of_neg ht.2] using hb t ht y.2 hy.2
      · simp only [F,indicator_of_notMem (show t ∉ Ici y.1 from hty),norm_zero]
        exact mul_nonneg hC (Real.rpow_nonneg (by linarith only [ht.2]) _)
    · exact hB
    · filter_upwards [ae_restrict_mem measurableSet_Ico,
        ae_restrict_of_ae (volume.ae_ne z.1)] with t ht htz
      have hqt : ContinuousWithinAt (fun y : ℝ × ℝ => q (t,y.2)) S z :=
        hq.comp (continuous_const.prodMk continuous_snd).continuousOn
          (fun y hy => ⟨ht,hy.2⟩) z hz
      by_cases hzt : z.1 < t
      · have hev : ∀ᶠ y in 𝓝[S] z, y.1 < t :=
          (continuous_fst.continuousWithinAt.tendsto).eventually (Iio_mem_nhds hzt)
        have heq : ∀ᶠ y in 𝓝[S] z, F y t = q (t,y.2) := by
          filter_upwards [hev] with y hy
          exact indicator_of_mem hy.le _
        exact hqt.congr_of_eventuallyEq heq (indicator_of_mem hzt.le _)
      · have htz' : t < z.1 := lt_of_le_of_ne (le_of_not_gt hzt) htz
        have hev : ∀ᶠ y in 𝓝[S] z, t < y.1 :=
          (continuous_fst.continuousWithinAt.tendsto).eventually (Ioi_mem_nhds htz')
        have heq : ∀ᶠ y in 𝓝[S] z, F y t = 0 := by
          filter_upwards [hev] with y hy
          exact indicator_of_notMem (not_le.mpr hy) _
        exact continuousWithinAt_const.congr_of_eventuallyEq heq
          (indicator_of_notMem (not_le.mpr htz') _)
  exact hc.congr (fun z hz => (hEq z hz).symm)
end

end CriticalCollapse.C3Fwd
