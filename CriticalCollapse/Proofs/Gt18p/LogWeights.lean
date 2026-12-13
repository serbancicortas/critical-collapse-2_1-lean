module

public import Mathlib

@[expose] public section

namespace CriticalCollapse
namespace Gt18p

open Set MeasureTheory intervalIntegral

/--: the elementary logarithmic kernel used to
bound `Λ̂(u,v)`. Values at the singular endpoint use Lean's total real logarithm;
all integration statements are insensitive to that single value. -/
noncomputable def logWeight (u v : ℝ) : ℝ := Real.log (v / (v - u))

/-- Graph node GT-18p#delta-geometry-log-estimates:
the incoming logarithmic kernel is integrable even at its lower endpoint. -/
theorem gt18p_logWeight_incoming_integrable (u a b : ℝ) :
    IntervalIntegrable (fun v => logWeight u v) volume a b := by
  have hshift : IntervalIntegrable (fun v => Real.log (v - u)) volume a b := by
    simpa using (intervalIntegrable_log' (a := a - u) (b := b - u)).comp_sub_right u
  have he : (fun v => Real.log v - Real.log (v - u)) =ᵐ[volume]
      (fun v => logWeight u v) := by
    filter_upwards [volume.ae_ne (0 : ℝ), volume.ae_ne u] with v hv hvu
    exact (Real.log_div hv (sub_ne_zero.mpr hvu)).symm
  exact (intervalIntegrable_log'.sub hshift).congr_ae (ae_restrict_of_ae he)

/-- Graph node GT-18p#delta-geometry-log-estimates:
the outgoing logarithmic kernel is integrable up to the diagonal. -/
theorem gt18p_logWeight_outgoing_integrable {v : ℝ} (hv : 0 < v) :
    IntervalIntegrable (fun u => logWeight u v) volume 0 v := by
  have hshift : IntervalIntegrable (fun u => Real.log (v - u)) volume 0 v := by
    simpa using ((intervalIntegrable_log' (a := 0) (b := v)).comp_sub_left v).symm
  have he : (fun u => Real.log v - Real.log (v - u)) =ᵐ[volume]
      (fun u => logWeight u v) := by
    filter_upwards [volume.ae_ne v] with u huv
    exact (Real.log_div hv.ne' (sub_ne_zero.mpr (Ne.symm huv))).symm
  exact (intervalIntegrable_const.sub hshift).congr_ae (ae_restrict_of_ae he)

/-- Graph node GT-18p#delta-geometry-log-estimates:
the exact elementary identity `∫₀ᵛ log(v/(v-u)) du = v`. -/
theorem gt18p_logWeight_outgoing_integral {v : ℝ} (hv : 0 < v) :
    (∫ u in 0..v, logWeight u v) = v := by
  have hshift : IntervalIntegrable (fun u => Real.log (v - u)) volume 0 v := by
    simpa using ((intervalIntegrable_log' (a := 0) (b := v)).comp_sub_left v).symm
  have he : (∫ u in 0..v, logWeight u v) =
      ∫ u in 0..v, Real.log v - Real.log (v - u) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [volume.ae_ne v] with u huv
    intro _
    exact Real.log_div hv.ne' (sub_ne_zero.mpr (Ne.symm huv))
  rw [he, integral_sub intervalIntegrable_const hshift,
    intervalIntegral.integral_const, integral_comp_sub_left, sub_self, sub_zero, integral_log]
  simp only [Real.log_zero, zero_mul, sub_zero, smul_eq_mul]
  ring

/-- Graph node GT-18p#delta-geometry-log-estimates:
the flat reciprocal-radius integral is exactly the logarithmic kernel off the diagonal. -/
theorem gt18p_reciprocal_gap_integral {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) :
    (∫ x in 0..u, (v - x)⁻¹) = logWeight u v := by
  rw [integral_comp_sub_left, sub_zero]
  rw [integral_inv_of_pos (sub_pos.mpr huv) (by linarith : 0 < v)]
  rfl

/-- Graph node GT-18p#delta-geometry-log-estimates:
an exact formula for the incoming logarithmic integral, including its singular endpoint. -/
theorem gt18p_logWeight_incoming_integral (u v : ℝ) :
    (∫ x in u..v, logWeight u x) =
      v * Real.log v - u * Real.log u - (v - u) * Real.log (v - u) := by
  have hshift : IntervalIntegrable (fun x => Real.log (x - u)) volume u v := by
    simpa using (intervalIntegrable_log' (a := 0) (b := v - u)).comp_sub_right u
  have he : (∫ x in u..v, logWeight u x) =
      ∫ x in u..v, Real.log x - Real.log (x - u) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [volume.ae_ne (0 : ℝ), volume.ae_ne u] with x hx hxu
    intro _
    exact Real.log_div hx (sub_ne_zero.mpr hxu)
  rw [he, intervalIntegral.integral_sub intervalIntegrable_log' hshift,
    integral_comp_sub_right, integral_log, integral_log]
  simp only [sub_self, Real.log_zero, zero_mul, sub_zero, add_zero]
  ring

/-- Graph node GT-18p#delta-geometry-log-estimates:
the incoming log integral is bounded uniformly by the outer coordinate. -/
theorem gt18p_logWeight_incoming_integral_le {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    (∫ x in u..v, logWeight u x) ≤ v := by
  rw [gt18p_logWeight_incoming_integral]
  by_cases hu0 : u = 0
  · simp only [hu0, sub_zero, zero_mul]
    linarith
  by_cases huv0 : u = v
  · simp [huv0, hu.trans huv]
  have hu' : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
  have hvu : 0 < v - u := sub_pos.mpr (lt_of_le_of_ne huv huv0)
  have hv : 0 < v := hu'.trans_le huv
  have h₁ := Real.log_le_sub_one_of_pos (div_pos hv hu')
  have h₂ := Real.log_le_sub_one_of_pos (div_pos hv hvu)
  rw [Real.log_div hv.ne' hu'.ne'] at h₁
  rw [Real.log_div hv.ne' hvu.ne'] at h₂
  have h₁' := mul_le_mul_of_nonneg_left h₁ hu
  have h₂' := mul_le_mul_of_nonneg_left h₂ hvu.le
  have he₁ : u * (v / u - 1) = v - u := by field_simp
  have he₂ : (v - u) * (v / (v - u) - 1) = u := by field_simp; ring
  rw [he₁] at h₁'
  rw [he₂] at h₂'
  nlinarith

/-- Graph node GT-18p#delta-geometry-log-estimates:
the outgoing integral of the full majorant `1 + log(v/(v-u))` equals `2v`. -/
theorem gt18p_logWeight_majorant_integral {v : ℝ} (hv : 0 < v) :
    (∫ u in 0..v, (1 + logWeight u v)) = 2 * v := by
  rw [intervalIntegral.integral_add intervalIntegrable_const
    (gt18p_logWeight_outgoing_integrable hv), intervalIntegral.integral_const,
    gt18p_logWeight_outgoing_integral hv]
  simp [smul_eq_mul]
  ring

/-- Graph node GT-18p#delta-geometry-log-estimates:
the last absorption step, with the smallness constant displayed explicitly.
This is an algebraic helper, not a replacement for deriving the geometric estimate. -/
theorem gt18p_geometry_absorb {Y C s B : ℝ} (h : Y ≤ C * s * Y + C * Real.sqrt B)
    (hY : 0 ≤ Y) (hsmall : C * s ≤ 1 / 2) : Y ≤ 2 * C * Real.sqrt B := by
  have hm := mul_le_mul_of_nonneg_right hsmall hY
  nlinarith

end Gt18p
end CriticalCollapse
