module

public import CriticalCollapse.Proofs.Ri211.PowerKernels

@[expose] public section
namespace CriticalCollapse.Rij276
open Set MeasureTheory Ri211

/-- Graph node RR-63A-C1, mixed scalar kernel in clause 6.6
(RR-63A-CLOSE L234,L242): exact one-half-power integration gives
incoming factor 2 sqrt(|u|/|v|) and outgoing factor two. -/
theorem lapse_mixed_kernel_integrals {u v : ℝ} (huv : u ≤ v) (hv : v < 0) :
    (∫ s in u..v, |s*v|^(-(1:ℝ)/2)) ≤ 2*Real.sqrt (|u|/|v|) ∧
    (∫ t in u..v, |u*t|^(-(1:ℝ)/2)) ≤ 2 := by
  have hu := huv.trans_lt hv
  have hU : 0 < |u| := abs_pos.mpr hu.ne
  have hV : 0 < |v| := abs_pos.mpr hv.ne
  have hp : (∫ t in u..v, |t|^(-(1:ℝ)/2)) ≤ |u|^((1:ℝ)/2)/((1:ℝ)/2) := by
    convert riaEs_positive_power_integral huv hv (by norm_num : (0:ℝ)<1/2) using 1; norm_num
  have hneg (x : ℝ) (hx : 0 < x) : x^(-(1:ℝ)/2) = (x^((1:ℝ)/2))⁻¹ := by
    rw [show -(1:ℝ)/2 = -((1:ℝ)/2) by ring,Real.rpow_neg hx.le]
  have ein (s : ℝ) : |s*v|^(-(1:ℝ)/2) = |v|^(-(1:ℝ)/2)*|s|^(-(1:ℝ)/2) := by
    rw [abs_mul,Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    ring
  have eout (t : ℝ) : |u*t|^(-(1:ℝ)/2) = |u|^(-(1:ℝ)/2)*|t|^(-(1:ℝ)/2) := by
    rw [abs_mul,Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  constructor
  · simp_rw [ein]
    rw [intervalIntegral.integral_const_mul]
    calc
      _ ≤ |v|^(-(1:ℝ)/2)*(|u|^((1:ℝ)/2)/((1:ℝ)/2)) :=
        mul_le_mul_of_nonneg_left hp (by positivity)
      _ = _ := by rw [Real.sqrt_eq_rpow,Real.div_rpow hU.le hV.le,hneg _ hV]; ring
  · simp_rw [eout]
    rw [intervalIntegral.integral_const_mul]
    calc
      _ ≤ |u|^(-(1:ℝ)/2)*(|u|^((1:ℝ)/2)/((1:ℝ)/2)) :=
        mul_le_mul_of_nonneg_left hp (by positivity)
      _ = _ := by rw [hneg _ hU]; field_simp

end CriticalCollapse.Rij276
