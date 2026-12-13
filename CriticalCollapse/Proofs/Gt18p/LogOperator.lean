module

public import CriticalCollapse.Proofs.Gt18p.LogWeights
public import CriticalCollapse.Proofs.Gt18p.WeightedSchwarz

@[expose] public section

namespace CriticalCollapse
namespace Gt18p

open Set MeasureTheory

/-- Graph node GT-18p#delta-geometry-log-estimates:
the logarithmic majorant is nonnegative, including the totalized diagonal value. -/
theorem logWeight_nonneg {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) : 0 ≤ logWeight u v := by
  by_cases he : u = v
  · simp [logWeight, he]
  have hgap : 0 < v - u := sub_pos.mpr (lt_of_le_of_ne huv he)
  apply Real.log_nonneg
  apply (one_le_div₀ hgap).2
  linarith

/-- Graph node GT-18p#delta-geometry-log-estimates:
pointwise weighted Cauchy–Schwarz gives the precise logarithmic loss for an incoming integral. -/
theorem volterra_gap_cauchy {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 u)) :
    (∫ x in 0..u, f x) ^ 2 ≤
      logWeight u v * (∫ x in 0..u, (v - x) * f x ^ 2) := by
  have hr : ContinuousOn (fun x => v - x) (Icc 0 u) := by fun_prop
  have hp : ∀ x ∈ Icc 0 u, 0 < v - x := by
    intro x hx
    linarith [hx.2]
  have hi := interval_weighted_integral_sq_le hu hr hf hp
  rw [gt18p_reciprocal_gap_integral hu huv] at hi
  exact hi

/-- Graph node GT-18p#delta-geometry-log-estimates:
the incoming Volterra operator maps the radius-gap weighted scalar energy to `L²`
with factor `v`, uniformly as the upper slice reaches the diagonal.
This is the one-dimensional estimate used before Fubini in the full geometry bound. -/
theorem volterra_gap_L2 {a v : ℝ} (ha : 0 ≤ a) (hav : a ≤ v) (hv : 0 < v)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 a)) :
    (∫ u in 0..a, (∫ x in 0..u, f x) ^ 2) ≤
      v * (∫ x in 0..a, (v - x) * f x ^ 2) := by
  let E := ∫ x in 0..a, (v - x) * f x ^ 2
  have hfc := hf.intervalIntegrable_of_Icc (μ := volume) ha
  have hFc : ContinuousOn (fun u => ∫ x in 0..u, f x) (Icc 0 a) := by
    simpa only [uIcc_of_le ha] using
      (intervalIntegral.continuousOn_primitive_interval' hfc (left_mem_uIcc : (0 : ℝ) ∈ uIcc 0 a))
  have hFint := (hFc.pow 2).intervalIntegrable_of_Icc (μ := volume) ha
  have hEc : ContinuousOn (fun x => (v - x) * f x ^ 2) (Icc 0 a) :=
    (continuous_const.sub continuous_id).continuousOn.mul (hf.pow 2)
  have hEint := hEc.intervalIntegrable_of_Icc (μ := volume) ha
  have hEpos : ∀ x ∈ Icc 0 a, 0 ≤ (v - x) * f x ^ 2 := by
    intro x hx
    exact mul_nonneg (sub_nonneg.mpr (hx.2.trans hav)) (sq_nonneg _)
  have hE : 0 ≤ E := intervalIntegral.integral_nonneg ha hEpos
  have hEae : ∀ᵐ x ∂volume.restrict (Ioc 0 a), 0 ≤ (v - x) * f x ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hEpos x (Ioc_subset_Icc_self hx)
  have hlog := gt18p_logWeight_outgoing_integrable hv
  have hlogA : IntervalIntegrable (fun u => logWeight u v) volume 0 a :=
    hlog.mono_set (by rw [uIcc_of_le ha, uIcc_of_le hv.le]; exact Icc_subset_Icc le_rfl hav)
  have hlogpos : ∀ᵐ u ∂volume.restrict (Ioc 0 v), 0 ≤ logWeight u v := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact logWeight_nonneg hu.1.le hu.2
  have hlogbound := intervalIntegral.integral_mono_interval le_rfl ha hav hlogpos hlog
  rw [gt18p_logWeight_outgoing_integral hv] at hlogbound
  have hi : (∫ u in 0..a, (∫ x in 0..u, f x) ^ 2) ≤ ∫ u in 0..a, E * logWeight u v := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo ha hFint (hlogA.const_mul E)
    intro u hu
    have huv : u < v := lt_of_lt_of_le hu.2 hav
    have hsub : Icc (0 : ℝ) u ⊆ Icc 0 a := Icc_subset_Icc le_rfl hu.2.le
    have hcs := volterra_gap_cauchy hu.1.le huv (hf.mono hsub)
    have hmono := intervalIntegral.integral_mono_interval le_rfl hu.1.le hu.2.le hEae hEint
    have hm := mul_le_mul_of_nonneg_left hmono (logWeight_nonneg hu.1.le huv.le)
    exact hcs.trans (by simpa only [E, mul_comm] using hm)
  rw [intervalIntegral.integral_const_mul] at hi
  have hm := mul_le_mul_of_nonneg_left hlogbound hE
  calc
    _ ≤ E * (∫ u in 0..a, logWeight u v) := hi
    _ ≤ E * v := hm
    _ = _ := by ring

end Gt18p
end CriticalCollapse
