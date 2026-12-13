module

public import CriticalCollapse.Proofs.Ri211.NullIntegral

@[expose] public section
namespace CriticalCollapse.Ria279
open Set MeasureTheory Ri211

/-- Graph node C2PHI-E, Step 2.4e (C2PHI-I L259–265): the actual
outgoing Z kernel is integrable and has bound 4*Z(u,v)*|v|, uniformly
for d>=3/4. This keeps the second scalar and incoming derivative weights. -/
theorem c2phiE_Z_integral {u v d : ℝ} (huv : u ≤ v) (hv : v < 0) (hd : 3/4 ≤ d) :
    IntervalIntegrable (fun t => |u|^(d-1/2)*|t|^(-d-1/2)) volume u v ∧
    (∫ t in u..v, |u|^(d-1/2)*|t|^(-d-1/2)) ≤
      4*(|u|^(d-1/2)*|v|^(-d-1/2))*|v| := by
  have hU : 0 < |u| := abs_pos.mpr (huv.trans_lt hv).ne
  have hV : 0 < |v| := abs_pos.mpr hv.ne
  have hc : ContinuousOn (fun t : ℝ => |t|^(-d-1/2)) (Icc u v) :=
    continuous_abs.continuousOn.rpow_const (fun t ht => Or.inl
      (abs_pos.mpr (ht.2.trans_lt hv).ne).ne')
  refine ⟨(continuousOn_const.mul hc).intervalIntegrable_of_Icc huv,?_⟩
  rw [intervalIntegral.integral_const_mul]
  have he : 0 < d-1/2 := by linarith only [hd]
  have hk := integral_negative_power huv hv he
  have hExp : -(d-1/2)-1 = -d-1/2 := by ring
  rw [hExp] at hk
  have hm := mul_le_mul_of_nonneg_left hk (Real.rpow_nonneg hU.le (d-1/2))
  have hrec : 1/(d-1/2) ≤ 4 := (div_le_iff₀ he).2 (by linarith only [hd])
  have hvpow : |v|^(-(d-1/2)) = |v|^(-d-1/2)*|v| := by
    calc
      _ = |v|^((-d-1/2)+1) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add hV,Real.rpow_one]
  rw [hvpow] at hm
  have hfinal := mul_le_mul_of_nonneg_left hrec
    (show 0 ≤ |u|^(d-1/2)*|v|^(-d-1/2)*|v| by positivity)
  apply hm.trans
  convert hfinal using 1 <;> ring

end CriticalCollapse.Ria279
