module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set MeasureTheory Filter
open scoped Topology

/-- Graph node STRIP2-B (STRIP2-CLOSE §2.7): a nonnegative
incoming coefficient gives the backward integral estimate with factor
one. This proves the integrating-factor sign and convergence rather
than inserting an absolute-value Gronwall loss. -/
theorem strip2B_backwardIntegratingFactor {a b : ℝ} (hab : a ≤ b)
    {f k F : ℝ → ℝ} (hk : ContinuousOn k (Icc a b))
    (hF : ContinuousOn F (Icc a b))
    (hf : ContinuousOn f (Icc a b))
    (hode : ∀ x ∈ Ioo a b, HasDerivAt f (k x*f x+F x) x)
    (hk0 : ∀ x ∈ Icc a b, 0 ≤ k x) (hzero : f b = 0) :
    ∀ x ∈ Icc a b, |f x| ≤ ∫ t in x..b, |F t| := by
  let K := fun x => ∫ t in a..x, k t
  let m := fun x => Real.exp (-K x)
  have hki : IntervalIntegrable k volume a b := hk.intervalIntegrable_of_Icc hab
  have hK : ContinuousOn K (Icc a b) := by
    simpa only [uIcc_of_le hab] using intervalIntegral.continuousOn_primitive_interval' hki left_mem_uIcc
  have hm : ContinuousOn m (Icc a b) := Real.continuous_exp.comp_continuousOn hK.neg
  have hdK : ∀ x ∈ Ioo a b, HasDerivAt K (k x) x := by
    intro x hx
    have hxc := (hk x ⟨hx.1.le,hx.2.le⟩).continuousAt (Icc_mem_nhds hx.1 hx.2)
    exact intervalIntegral.integral_hasDerivAt_right
      ((hk.mono (Icc_subset_Icc le_rfl hx.2.le)).intervalIntegrable_of_Icc hx.1.le)
      ((hk.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx) hxc
  have hd : ∀ x ∈ Ioo a b, HasDerivAt (fun t => m t*f t) (m x*F x) x := by
    intro x hx
    convert ((hdK x hx).neg.exp).mul (hode x hx) using 1
    dsimp [m]
    ring
  intro x hx
  have hmap : Icc x b ⊆ Icc a b := Icc_subset_Icc hx.1 le_rfl
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.2
    ((hm.mul hf).mono hmap)
    (fun t ht => hd t ⟨hx.1.trans_lt ht.1,ht.2⟩)
    (((hm.mul hF).mono hmap).intervalIntegrable_of_Icc hx.2)
  simp only [Pi.mul_apply,hzero,mul_zero,zero_sub] at hftc
  have hmono : ∀ t ∈ Icc x b, m t ≤ m x := by
    intro t ht
    apply Real.exp_le_exp.mpr
    dsimp [K]
    have hxti : IntervalIntegrable k volume x t := (hk.mono (Icc_subset_Icc hx.1 ht.2)).intervalIntegrable_of_Icc ht.1
    have haXi : IntervalIntegrable k volume a x := (hk.mono (Icc_subset_Icc le_rfl hx.2)).intervalIntegrable_of_Icc hx.1
    have hadd := intervalIntegral.integral_add_adjacent_intervals haXi hxti
    have hnonneg := intervalIntegral.integral_nonneg (μ := volume) ht.1
      (fun s hs => hk0 s ⟨hx.1.trans hs.1,hs.2.trans ht.2⟩)
    linarith
  have hint : |∫ t in x..b, m t*F t| ≤ m x*(∫ t in x..b, |F t|) := by
    calc
      _ ≤ ∫ t in x..b, |m t*F t| := intervalIntegral.abs_integral_le_integral_abs hx.2
      _ ≤ ∫ t in x..b, m x*|F t| := by
        apply intervalIntegral.integral_mono_on hx.2
          (((hm.mul hF).abs.mono hmap).intervalIntegrable_of_Icc hx.2)
          (((hF.abs.const_mul (m x)).mono hmap).intervalIntegrable_of_Icc hx.2)
        intro t ht
        rw [Pi.mul_apply,abs_mul,abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_right (hmono t ht) (abs_nonneg _)
      _ = _ := intervalIntegral.integral_const_mul _ _
  rw [hftc,abs_neg,abs_mul,abs_of_pos (Real.exp_pos _)] at hint
  exact (mul_le_mul_iff_right₀ (Real.exp_pos (-K x))).mp hint

end CriticalCollapse.RrChainC
