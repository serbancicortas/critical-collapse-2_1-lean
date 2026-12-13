module

public import CriticalCollapse.Proofs.H4Glue.Pasting
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.H4Glue
open Set MeasureTheory intervalIntegral

/-- Graph node H4-GLUE (H4-CHECK L260–262): the source singular
kernel itself has a uniform 14/23 power integral bound on the whole
cone interval, including intervals crossing zero. -/
theorem h4Glue_singular_integral {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      |∫ s in x..y, (1+|s|^(-(9/23:ℝ)))| ≤ K*|x-y|^(14/23:ℝ) := by
  let F := fun s : ℝ => 1+|s|^(-(9/23:ℝ))
  let H := fun x : ℝ => ∫ s in a..x, F s
  have hi : IntegrableOn F (Icc a b) :=
    (continuousOn_const.integrableOn_Icc).add
      (Upg277.h4Glue_abs_rpow_integrable ha hb (by norm_num))
  have hInt (x : ℝ) (hx : x ∈ Icc a b) : IntervalIntegrable F volume a x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hx.1).mpr
      (hi.mono_set (Icc_subset_Icc le_rfl hx.2))
  have hH : ContinuousOn H (Icc a b) := by
    simpa only [uIcc_of_le (ha.trans hb).le] using
      (continuousOn_primitive_interval
        (show IntegrableOn F (uIcc a b) by simpa only [uIcc_of_le (ha.trans hb).le] using hi))
  have hF (x : ℝ) (hx : x ≠ 0) : ContinuousAt F x :=
    continuousAt_const.add (continuousAt_id.abs.rpow_const (Or.inl (abs_ne_zero.mpr hx)))
  have hd : ∀ x ∈ Icc a b, x ≠ 0 → HasDerivWithinAt H (F x) (Icc a b) x := by
    intro x hx hx0
    have hm : StronglyMeasurableAtFilter F (nhds x) volume :=
      ContinuousAt.stronglyMeasurableAtFilter
        isOpen_ne (fun t ht => hF t ht) x hx0
    exact (integral_hasDerivAt_right (hInt x hx) hm (hF x hx0)).hasDerivWithinAt
  have hbound : ∀ x ∈ Icc a b, x ≠ 0 → |F x| ≤ 1*(1+|x|^((14/23:ℝ)-1)) := by
    intro x hx hx0
    dsimp only [F]
    rw [abs_of_nonneg (by positivity),show (14/23:ℝ)-1= -(9/23:ℝ) by norm_num,one_mul]
  have hh := Upg277.h4Glue_holder_signed ha hb (by norm_num : (0:ℝ)<14/23)
    (by norm_num : (14/23:ℝ)≤1) (by norm_num : (0:ℝ)≤1) hH hd hbound
  have hK : 0 ≤ 1*((-a)^(1-(14/23:ℝ))+1/(14/23:ℝ))+
      1*(b^(1-(14/23:ℝ))+1/(14/23:ℝ)) := by
    have h1 := Real.rpow_nonneg (neg_nonneg.mpr ha.le) (1-(14/23:ℝ))
    have h2 := Real.rpow_nonneg hb.le (1-(14/23:ℝ))
    linarith only [h1,h2]
  refine ⟨1*((-a)^(1-(14/23:ℝ))+1/(14/23:ℝ))+
    1*(b^(1-(14/23:ℝ))+1/(14/23:ℝ)),hK,?_⟩
  intro x hx y hy
  have he : H y-H x = ∫ s in x..y, F s := integral_interval_sub_left (hInt y hy) (hInt x hx)
  have h := hh y hy x hx
  rw [he,abs_sub_comm y x] at h
  exact h

end CriticalCollapse.H4Glue
