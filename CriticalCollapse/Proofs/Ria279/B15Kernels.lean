module

public import CriticalCollapse.Proofs.Rij276.LapseKernels
public import CriticalCollapse.Proofs.Ria279.FifthZIntegral

@[expose] public section
namespace CriticalCollapse.Ria279
open Set MeasureTheory Ri211 Rij276

/-- Graph node RIB-B15, Step 2 (RI-GAPS-B L136–145): both incoming
integrable powers have uniform coefficients on 3/4 ≤ d. -/
theorem ribB15_power_integrals {u v d : ℝ} (huv : u ≤ v) (hv : v < 0)
    (hd : 3/4 ≤ d) :
    (∫ s in u..v, |s|^(d-1)) ≤ (4/3)*|u|^d ∧
    (∫ s in u..v, |s|^(d-3/2)) ≤ 4*|u|^(d-1/2) := by
  have hd0 : 0 < d := by linarith only [hd]
  have he0 : 0 < d-1/2 := by linarith only [hd]
  have h1 := riaEs_positive_power_integral huv hv hd0
  have h2 := riaEs_positive_power_integral huv hv he0
  have he : d-1/2-1 = d-3/2 := by ring
  rw [he] at h2
  constructor
  · exact h1.trans ((div_le_iff₀ hd0).2 (by
      have hh := Real.rpow_nonneg (abs_nonneg u) d
      nlinarith only [mul_nonneg (show 0 ≤ d-3/4 by linarith only [hd]) hh]))
  · exact h2.trans ((div_le_iff₀ he0).2 (by
      have hh := Real.rpow_nonneg (abs_nonneg u) (d-1/2)
      nlinarith only [mul_nonneg (show 0 ≤ d-3/4 by linarith only [hd]) hh]))

/-- Graph node RIB-B15, Step 4 (RI-GAPS-B L151–155): the outgoing
lapse kernel integrates with coefficient four and the exact endpoint weight. -/
theorem ribB15_outgoing_integral {u v d : ℝ} (huv : u ≤ v) (hv : v < 0)
    (hd : 3/4 ≤ d) :
    IntervalIntegrable (fun t => |u|^(d+1/2)*|t|^(-d-1/2)) volume u v ∧
    (∫ t in u..v, |u|^(d+1/2)*|t|^(-d-1/2)) ≤
      4*(|u|^(d+1/2)*|v|^(-d+1/2)) := by
  have hU : 0 < |u| := abs_pos.mpr (huv.trans_lt hv).ne
  have hc := negative_segment_power_continuous (u := u) (e := -d-1/2) hv
  refine ⟨(continuousOn_const.mul hc).intervalIntegrable_of_Icc huv,?_⟩
  rw [intervalIntegral.integral_const_mul]
  have he : 0 < d-1/2 := by linarith only [hd]
  have hk := integral_negative_power huv hv he
  have hx : -(d-1/2)-1 = -d-1/2 := by ring
  rw [hx] at hk
  have hm := mul_le_mul_of_nonneg_left hk (Real.rpow_nonneg hU.le (d+1/2))
  have hrec : 1/(d-1/2) ≤ 4 := (div_le_iff₀ he).2 (by linarith only [hd])
  have hfinal := mul_le_mul_of_nonneg_right hrec
    (show 0 ≤ |u|^(d+1/2)*|v|^(-d+1/2) by positivity)
  apply hm.trans
  rw [show -(d-1/2) = -d+1/2 by ring]
  convert hfinal using 1; ring

end CriticalCollapse.Ria279
