module

public import CriticalCollapse.Proofs.RrChainA.FirstLapseMajorant

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set MeasureTheory

/-- K5d/K6d and RR-F1-L1. Clipping the incoming integral at the seam
preserves the clean second- and third-jet weights. One estimate handles
both powers, with the clipped left and right endpoints kept explicit. -/
theorem rrF1L1_higherForcingClippedIntegral {u a v d k C : ℝ}
    {F : ℝ → ℝ} (hua : u ≤ a) (hav : a ≤ v) (hv : v < 0) (hd : 0 ≤ d)
    (hC : 0 ≤ C) (hInt : IntervalIntegrable F volume u a)
    (hF : ∀ t ∈ Icc u a, |F t| ≤ C*(|t|^d*|v|^(-d-k))) :
    |∫ t in u..a, F t| ≤ C*(|u|^(d+1)*|v|^(-d-k)) := by
  have hu0 := (hua.trans hav).trans_lt hv
  have hU : 0 < |u| := abs_pos.mpr hu0.ne
  let M := C*(|u|^d*|v|^(-d-k))
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hBound (t : ℝ) (ht : t ∈ Icc u a) : |F t| ≤ M := by
    have ht0 : t < 0 := (ht.2.trans hav).trans_lt hv
    have htu : |t| ≤ |u| := by
      rw [abs_of_neg ht0,abs_of_neg hu0]
      exact neg_le_neg ht.1
    exact (hF t ht).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) htu hd)
        (Real.rpow_nonneg (abs_nonneg _) _)) hC)
  have hGap : a-u ≤ |u| := by rw [abs_of_neg hu0]; linarith only [hav,hv]
  calc
    _ ≤ ∫ t in u..a, |F t| := intervalIntegral.abs_integral_le_integral_abs hua
    _ ≤ ∫ _ in u..a, M := intervalIntegral.integral_mono_on hua hInt.abs intervalIntegrable_const hBound
    _ = (a-u)*M := by rw [intervalIntegral.integral_const,smul_eq_mul]
    _ ≤ |u| * M := mul_le_mul_of_nonneg_right hGap hM
    _ = _ := by
      dsimp only [M]
      rw [Real.rpow_add hU,Real.rpow_one]
      ring

end CriticalCollapse.RrChainA
