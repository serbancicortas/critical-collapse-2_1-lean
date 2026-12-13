module

public import CriticalCollapse.Proofs.Ria279.WeightedSecondFormula

@[expose] public section
namespace CriticalCollapse.RrChainA

/-- The Leibniz terms of the second weighted scalar cone jet obey
the T2-7 weight. The curvature term uses the second cubic-scalar
weight, while the other terms use the first. -/
theorem r63b4_weightedSecondLeibnizBound {S U V X Z C J f f1 f2 rv rvv : ℝ}
    (hS : 0 < S) (_hU : 0 ≤ U) (hV : 0 < V) (hX : 0 ≤ X) (hZ : 0 ≤ Z)
    (hC : 0 ≤ C) (hJ : 0 ≤ J)
    (hZT : Z ≤ X/V) (hsmall : S^2*U*Z*V ≤ 1)
    (hf : |f| ≤ C*S^6*Z) (hf' : |f| ≤ C*S^4*Z*V)
    (hf1 : |f1| ≤ C*S^4*Z) (hf2 : |f2| ≤ C*S^2*X/V)
    (hrv : |rv| ≤ 1) (hrvv : |rvv| ≤ J*S^2*X*U/V) :
    |S*f2+(rv*f1+rv*f1)/(2*S)+f*(rvv/(2*S)-rv*rv/(4*S^3))| ≤
      (3*C+J*C)*S^3*X/V := by
  have h1 : |S*f2| ≤ C*S^3*X/V := by
    rw [abs_mul,abs_of_pos hS]
    calc
      _ ≤ S*(C*S^2*X/V) := mul_le_mul_of_nonneg_left hf2 hS.le
      _ = _ := by ring
  have h2 : |rv*f1/S| ≤ C*S^3*X/V := by
    have ha : |rv*f1| ≤ C*S^4*Z := by
      rw [abs_mul]
      simpa only [one_mul] using mul_le_mul hrv hf1 (abs_nonneg _) zero_le_one
    rw [abs_div,abs_of_pos hS]
    apply (div_le_iff₀ hS).2
    calc
      _ ≤ C*S^4*Z := ha
      _ ≤ C*S^4*(X/V) := mul_le_mul_of_nonneg_left hZT (by positivity)
      _ = _ := by ring
  have h3 : |f*(rvv/(2*S))| ≤ J*C*S^3*X/(2*V) := by
    rw [abs_mul,abs_div,abs_of_pos (by positivity : 0 < 2*S)]
    calc
      _ ≤ (C*S^4*Z*V)*(J*S^2*X*U/V/(2*S)) := by gcongr
      _ = (J*C*S^3*X/(2*V))*(S^2*U*Z*V) := by field_simp
      _ ≤ _ := by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hsmall (show 0 ≤ J*C*S^3*X/(2*V) by positivity)
  have h4 : |f*(rv*rv/(4*S^3))| ≤ C*S^3*X/(4*V) := by
    rw [abs_mul,abs_div,abs_of_pos (by positivity : 0 < 4*S^3),abs_mul]
    calc
      _ ≤ (C*S^6*Z)*(1*1/(4*S^3)) := by gcongr
      _ = (C*S^3/4)*Z := by field_simp
      _ ≤ (C*S^3/4)*(X/V) := mul_le_mul_of_nonneg_left hZT (by positivity)
      _ = _ := by ring
  rw [show S*f2+(rv*f1+rv*f1)/(2*S)+f*(rvv/(2*S)-rv*rv/(4*S^3)) =
    S*f2+rv*f1/S+f*(rvv/(2*S))-f*(rv*rv/(4*S^3)) by ring]
  have ha := abs_sub (S*f2+rv*f1/S+f*(rvv/(2*S))) (f*(rv*rv/(4*S^3)))
  have hb := abs_add_le (S*f2+rv*f1/S) (f*(rvv/(2*S)))
  have hc := abs_add_le (S*f2) (rv*f1/S)
  have h5 : 0 ≤ C*S^3*X/V := by positivity
  have h6 : 0 ≤ J*C*S^3*X/V := by positivity
  rw [show (3*C+J*C)*S^3*X/V = 3*(C*S^3*X/V)+(J*C*S^3*X/V) by ring]
  rw [show J*C*S^3*X/(2*V) = (J*C*S^3*X/V)/2 by ring] at h3
  rw [show C*S^3*X/(4*V) = (C*S^3*X/V)/4 by ring] at h4
  linarith only [h1,h2,h3,h4,ha,hb,hc,h5,h6]

end CriticalCollapse.RrChainA
