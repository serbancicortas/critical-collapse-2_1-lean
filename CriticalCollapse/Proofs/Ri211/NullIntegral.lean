module

public import CriticalCollapse.Proofs.Ri211.IntegralTools

@[expose] public section
namespace CriticalCollapse.Ri211
open Set MeasureTheory

/-- Graph node P:main-proposition-region-i#improve-A2-gamma (arXiv v1 L.1138):
the exact integral of the singular cubic kernel is bounded by its endpoint
power, with the explicit factor 1/d. -/
theorem improveA2_kernel {u v d : ℝ} (huv : u ≤ v) (hv : v < 0) (hd : 0 < d) :
    (∫ t in u..v, (|u|/|t|)^d/|t|) ≤ (|u|/|v|)^d/d := by
  have hu := huv.trans_lt hv
  have hU : 0 < |u| := abs_pos.mpr hu.ne
  have hV : 0 < |v| := abs_pos.mpr hv.ne
  have he : (∫ t in u..v, (|u|/|t|)^d/|t|) =
      |u|^d*(∫ t in u..v, |t|^(-d-1)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le huv] at ht
    have ht0 : 0 < |t| := abs_pos.mpr (ht.2.trans_lt hv).ne
    dsimp only
    rw [Real.div_rpow hU.le ht0.le,Real.rpow_sub ht0,
      Real.rpow_one,Real.rpow_neg ht0.le]
    ring
  rw [he]
  have hh := mul_le_mul_of_nonneg_left (integral_negative_power huv hv hd)
    (Real.rpow_nonneg hU.le d)
  convert hh using 1
  rw [Real.div_rpow hU.le hV.le,Real.rpow_neg hV.le]
  ring

/-- Graph node P:main-proposition-region-i#improve-A2-gamma (arXiv v1 L.1138):
the complete one-dimensional integration estimate. The two scalar terms
are controlled by their actual outgoing flux and logarithmic Schwarz weight. -/
theorem improveA2_null_integral {u v d C : ℝ} (huv : u ≤ v) (hv : v < 0)
    (hd : 0 < d) (hC : 0 ≤ C) {A b g : ℝ → ℝ}
    (hA : ContinuousOn A (Icc u v)) (hb : ContinuousOn b (Icc u v))
    (hg : ContinuousOn g (Icc u v))
    (hAb : ∀ t ∈ Icc u v, A t ≤ 80*C*|u|^2*((|u|/|t|)^d/|t|))
    (hgb : ∀ t ∈ Icc u v, (g t)^2 ≤ (|u| *|t|)⁻¹) :
    (∫ t in u..v, A t+|u| *|b t|^2+|u| *|g t| *|b t|) ≤
      (80*C/d)*|u|^2*(|u|/|v|)^d + |u| *(∫ t in u..v, (b t)^2)+
      |u| *Real.sqrt ((Real.log (|u|/|v|)/|u|)*(∫ t in u..v, (b t)^2)) := by
  have hu := huv.trans_lt hv
  have hU : 0 < |u| := abs_pos.mpr hu.ne
  have hT : ∀ t ∈ Icc u v, |t| ≠ 0 := fun t ht => (abs_pos.mpr (ht.2.trans_lt hv).ne).ne'
  have htc : ContinuousOn (fun t : ℝ => |t|) (Icc u v) := continuous_abs.continuousOn
  have hkc : ContinuousOn (fun t => (|u|/|t|)^d/|t|) (Icc u v) :=
    (continuousOn_const.div htc hT |>.rpow_const (fun t ht => Or.inl
      (div_ne_zero hU.ne' (hT t ht)))).div htc hT
  have hiA := intervalIntegral.integral_mono_on huv (hA.intervalIntegrable_of_Icc (μ := volume) huv)
    ((continuousOn_const.mul hkc).intervalIntegrable_of_Icc (μ := volume) huv) hAb
  simp only [Pi.mul_apply] at hiA
  rw [intervalIntegral.integral_const_mul] at hiA
  have hk := mul_le_mul_of_nonneg_left (improveA2_kernel huv hv hd)
    (show 0 ≤ 80*C*|u|^2 by positivity)
  have hAA : (∫ t in u..v, A t) ≤ (80*C/d)*|u|^2*(|u|/|v|)^d := by
    apply hiA.trans
    convert hk using 1; ring
  have hgc : ContinuousOn (fun t => (|u| *|t|)⁻¹) (Icc u v) :=
    (continuousOn_const.mul htc).inv₀ (fun t ht => mul_ne_zero hU.ne' (hT t ht))
  have hiG := intervalIntegral.integral_mono_on huv
    ((hg.pow 2).intervalIntegrable_of_Icc (μ := volume) huv) (hgc.intervalIntegrable_of_Icc (μ := volume) huv) hgb
  have heG : (∫ t in u..v, (|u| *|t|)⁻¹) = Real.log (|u|/|v|)/|u| := by
    simp_rw [mul_inv_rev]
    rw [intervalIntegral.integral_mul_const,integral_abs_inv huv hv]
    ring
  rw [heG] at hiG
  have hE : 0 ≤ ∫ t in u..v, (b t)^2 :=
    intervalIntegral.integral_nonneg huv (fun _ _ => sq_nonneg _)
  have hSch := interval_abs_schwarz huv hg.abs hb.abs
  simp_rw [sq_abs] at hSch
  have hSch' := hSch.trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hiG hE))
  have hSch'' : (∫ t in u..v, |g t| *|b t|) ≤
      Real.sqrt ((Real.log (|u|/|v|)/|u|)*(∫ t in u..v, (b t)^2)) :=
    (le_abs_self _).trans hSch'
  have hBc : IntervalIntegrable (fun t => |u| * |b t|^2) volume u v := (continuousOn_const.mul (hb.abs.pow 2)).intervalIntegrable_of_Icc (μ := volume) huv
  have hCc : IntervalIntegrable (fun t => |u| * |g t| * |b t|) volume u v := ((continuousOn_const.mul hg.abs).mul hb.abs).intervalIntegrable_of_Icc (μ := volume) huv
  rw [intervalIntegral.integral_add ((hA.intervalIntegrable_of_Icc (μ := volume) huv).add hBc) hCc,
    intervalIntegral.integral_add (hA.intervalIntegrable_of_Icc (μ := volume) huv) hBc,
    intervalIntegral.integral_const_mul]
  have heC : (∫ t in u..v, |u| *|g t| *|b t|) = |u| *(∫ t in u..v, |g t| *|b t|) := by
    simp_rw [mul_assoc]
    exact intervalIntegral.integral_const_mul _ _
  rw [heC]
  simp_rw [sq_abs]
  simp only [sq_abs] at hAA
  nlinarith only [hAA,mul_le_mul_of_nonneg_left hSch'' hU.le]

end CriticalCollapse.Ri211
