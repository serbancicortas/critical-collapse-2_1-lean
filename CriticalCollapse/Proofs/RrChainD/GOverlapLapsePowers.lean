module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.RrChainD

/-- STRIP2-CLOSE §3.1, Region I part of the outgoing cone. The
matching-curve inequality absorbs the logarithmic lapse error terms
after changing from the centre coordinate to the outgoing power chart. -/
theorem strip2G_overlapLapsePowers {T W K a m d : ℝ}
    (hT : 0 < T) (hT1 : T ≤ 1) (hW : 0 < W) (hW1 : W ≤ 1)
    (hK : 0 < K) (ha : 0 ≤ a) (hm : 0 ≤ m) (hd : 0 ≤ d)
    (hcurve : K*T^(a+2) ≤ W^(2*m)) (j : ℝ) :
    T^(d+1/2)*W^(m-j) ≤ W^(m-j)*T^(-(1 : ℝ)/2) ∧
    T^(a+1)*W^(-j) ≤ K^(-(1 : ℝ)/2)*(W^(m-j)*T^(-(1 : ℝ)/2)) ∧
    W^(4*m-j) ≤ W^(m-j)*T^(-(1 : ℝ)/2) := by
  have hhalf := Real.rpow_le_rpow (by positivity : 0 ≤ K*T^(a+2))
    hcurve (by norm_num : (0 : ℝ) ≤ 1/2)
  rw [Real.mul_rpow hK.le (by positivity),← Real.rpow_mul hT.le,
    ← Real.rpow_mul hW.le] at hhalf
  rw [show (a+2)*((1 : ℝ)/2) = 1+a/2 by ring,
    show 2*m*((1 : ℝ)/2) = m by ring] at hhalf
  have hroot : T^(1+a/2) ≤ K^(-(1 : ℝ)/2)*W^m := by
    have e : K^(-(1 : ℝ)/2)*K^((1 : ℝ)/2) = 1 := by
      rw [← Real.rpow_add hK]
      norm_num
    have H := mul_le_mul_of_nonneg_left hhalf
      (Real.rpow_nonneg hK.le (-(1 : ℝ)/2))
    simpa only [← mul_assoc,e,one_mul] using H
  have hcoef := (Real.rpow_le_rpow_of_exponent_ge hT hT1
    (show 1+a/2 ≤ a+3/2 by linarith)).trans hroot
  have hinv : 1 ≤ T^(-(1 : ℝ)/2) := by
    rw [← Real.rpow_zero T]
    exact Real.rpow_le_rpow_of_exponent_ge hT hT1 (by norm_num)
  refine ⟨?_,?_,?_⟩
  · exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hT hT1 (by linarith)) (by positivity)
      |>.trans_eq (mul_comm _ _)
  · calc
      _ = T^(a+3/2)*W^(-j)*T^(-(1 : ℝ)/2) := by
        rw [mul_right_comm,← Real.rpow_add hT,
          show a+3/2+(-(1 : ℝ)/2) = a+1 by ring]
      _ ≤ (K^(-(1 : ℝ)/2)*W^m)*W^(-j)*T^(-(1 : ℝ)/2) := by gcongr
      _ = _ := by rw [Real.rpow_sub hW]; rw [Real.rpow_neg hW.le]; ring
  · exact (Real.rpow_le_rpow_of_exponent_ge hW hW1 (by linarith)).trans
      (le_mul_of_one_le_right (by positivity) hinv)

/-- STRIP2-CLOSE §3.1, upper width comparison. Converts the power-chart
bound for outgoing lapse derivatives into the manuscript lapse weight
on the negative part of the perturbed outgoing cone. -/
theorem strip2G_overlapLapseWeight {T W K a m : ℝ}
    (hT : 0 < T) (hW : 0 < W)
    (hwidth : W^(m/(a+2)) ≤ K*T^((1 : ℝ)/2)) (j : ℝ) :
    W^(m-j)*T^(-(1 : ℝ)/2) ≤ K*W^(m-j-m/(a+2)) := by
  have h := mul_le_mul_of_nonneg_right hwidth
    (show 0 ≤ W^(m-j-m/(a+2))*T^(-(1 : ℝ)/2) by positivity)
  calc
    _ = W^(m/(a+2))*(W^(m-j-m/(a+2))*T^(-(1 : ℝ)/2)) := by
      rw [← mul_assoc,← Real.rpow_add hW,
        show m/(a+2)+(m-j-m/(a+2)) = m-j by ring]
    _ ≤ (K*T^((1 : ℝ)/2))*
        (W^(m-j-m/(a+2))*T^(-(1 : ℝ)/2)) := h
    _ = (K*W^(m-j-m/(a+2)))*
        (T^((1 : ℝ)/2)*T^(-(1 : ℝ)/2)) := by ring
    _ = _ := by rw [← Real.rpow_add hT]; norm_num

end CriticalCollapse.RrChainD
