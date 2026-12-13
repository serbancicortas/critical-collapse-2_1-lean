module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
namespace CriticalCollapse.RrChainD

/-- STRIP2-CLOSE section 4.2: the permitted raw scalar edge datum
implies the square-root transport datum. The coefficient is fixed before
the point and no square-root datum is assumed. -/
theorem strip2G_scalarEdgeWeights {T W r f a m C : ℝ}
    (hT : 0 < T) (hC : 1 ≤ C) (hrsize : r ≤ C*T) :
    (|f| ≤ C*(T^(a+1)+W^(m-1)*T^(-(1 : ℝ)/2)) →
      |Real.sqrt r*f| ≤ C^2*(T^(a+(3 : ℝ)/2)+W^(m-1))) ∧
    (|f| ≤ C*T^(-1 : ℝ) →
      |Real.sqrt r*f| ≤ C^2*T^(-(1 : ℝ)/2)) := by
  have hC0 : 0 ≤ C := by linarith
  have hS : Real.sqrt r ≤ C*Real.sqrt T := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt hT.le]
    exact hrsize.trans (mul_le_mul_of_nonneg_right (by nlinarith only [hC] : C ≤ C^2) hT.le)
  have E1 : Real.sqrt T*(T^(a+1)+W^(m-1)*T^(-(1 : ℝ)/2)) =
      T^(a+(3 : ℝ)/2)+W^(m-1) := by
    rw [Real.sqrt_eq_rpow,mul_add]
    have H1 : T^((1 : ℝ)/2)*T^(a+1) = T^(a+(3 : ℝ)/2) := by
      rw [← Real.rpow_add hT]; congr 1; ring
    have H2 : T^((1 : ℝ)/2)*T^(-(1 : ℝ)/2) = 1 := by
      rw [← Real.rpow_add hT]; norm_num
    calc
      _ = T^((1 : ℝ)/2)*T^(a+1)+W^(m-1)*(T^((1 : ℝ)/2)*T^(-(1 : ℝ)/2)) := by ring
      _ = _ := by rw [H1,H2]; ring
  have E2 : Real.sqrt T*T^(-1 : ℝ) = T^(-(1 : ℝ)/2) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_add hT]
    congr 1
    norm_num
  constructor
  · intro hf
    rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg r)]
    calc
      _ ≤ (C*Real.sqrt T)*(C*(T^(a+1)+W^(m-1)*T^(-(1 : ℝ)/2))) :=
        mul_le_mul hS hf (abs_nonneg _) (by positivity)
      _ = C^2*(Real.sqrt T*(T^(a+1)+W^(m-1)*T^(-(1 : ℝ)/2))) := by ring
      _ = _ := by rw [E1]
  · intro hf
    rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg r)]
    calc
      _ ≤ (C*Real.sqrt T)*(C*T^(-1 : ℝ)) :=
        mul_le_mul hS hf (abs_nonneg _) (by positivity)
      _ = C^2*(Real.sqrt T*T^(-1 : ℝ)) := by ring
      _ = _ := by rw [E2]

end CriticalCollapse.RrChainD
