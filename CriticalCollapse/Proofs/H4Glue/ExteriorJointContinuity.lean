module

public import CriticalCollapse.Proofs.H4Glue.ExteriorBound

@[expose] public section
namespace CriticalCollapse.H4Glue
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

end CriticalCollapse.H4Glue
