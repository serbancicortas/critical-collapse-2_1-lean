module

public import CriticalCollapse.Proofs.RrChainD.Transport
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set Rrx294

/-- Graph node STRIP2-G (STRIP2-CLOSE sections 4.2--4.5): powers of
absolute ingoing time are integrable on every closed negative-time slice,
including the two endpoints. -/
theorem strip2_powerIntegrable {u v : ℝ} (huv : u ≤ v) (hv : v < 0) (p : ℝ) :
    IntervalIntegrable (fun s : ℝ => |s| ^ p) MeasureTheory.volume u v := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le huv]
  exact continuous_abs.continuousOn.rpow_const
    (fun s hs => Or.inl (abs_ne_zero.mpr (lt_of_le_of_lt hs.2 hv).ne))

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4, power integration):
the exact integral of an arbitrary nonlogarithmic time power retains
both cone endpoints. -/
theorem strip2_powerIntegral {u v p : ℝ} (huv : u ≤ v) (hv : v < 0) (hp : p ≠ -1) :
    (∫ s in u..v, |s| ^ p) = (|u| ^ (p+1) - |v| ^ (p+1)) / (p+1) := by
  have he : (∫ s in u..v, |s| ^ p) = ∫ s in u..v, (-s) ^ p := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le huv] at hs
    change |s| ^ p = (-s) ^ p
    rw [abs_of_neg (lt_of_le_of_lt hs.2 hv)]
  rw [he, intervalIntegral.integral_comp_neg (fun x : ℝ => x ^ p)]
  have h0 : (0 : ℝ) ∉ uIcc (-v) (-u) := by
    rw [uIcc_of_le (neg_le_neg huv)]
    intro h
    linarith only [h.1, hv]
  rw [integral_rpow (Or.inr ⟨hp,h0⟩), abs_of_neg (huv.trans_lt hv), abs_of_neg hv]

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4): an integrable time
power above exponent -1 is bounded using only the current time. -/
theorem strip2_powerIntegralUpper {u v p : ℝ}
    (huv : u ≤ v) (hv : v < 0) (hp : -1 < p) :
    (∫ s in u..v, |s| ^ p) ≤ |u| ^ (p+1) / (p+1) := by
  rw [strip2_powerIntegral huv hv (ne_of_gt hp)]
  exact div_le_div_of_nonneg_right (sub_le_self _ (Real.rpow_nonneg (abs_nonneg v) _))
    (by linarith)

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4): an integrable time
power below exponent -1 retains the lower scale at the outgoing cone. -/
theorem strip2_powerIntegralLowerScale {u v p : ℝ}
    (huv : u ≤ v) (hv : v < 0) (hp : p < -1) :
    (∫ s in u..v, |s| ^ p) ≤ |v| ^ (p+1) / (-(p+1)) := by
  rw [strip2_powerIntegral huv hv (ne_of_lt hp)]
  have he : (|u| ^ (p+1) - |v| ^ (p+1)) / (p+1) =
      (|v| ^ (p+1) - |u| ^ (p+1)) / (-(p+1)) := by rw [div_neg, ← neg_div, neg_sub]
  rw [he]
  exact div_le_div_of_nonneg_right (sub_le_self _ (Real.rpow_nonneg (abs_nonneg u) _))
    (by linarith)

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.3): integrate the
complete first-lapse source weight, including the outgoing-cone loss. -/
theorem strip2G_firstLapseWeightIntegral {u v a W b : ℝ}
    (huv : u ≤ v) (hv : v < 0) (ha : 0 ≤ a) (hW : 0 ≤ W) :
    (∫ s in u..v, |s| ^ a + W ^ b * |s| ^ (-(3 : ℝ)/2)) ≤
      |u| ^ (a+1) / (a+1) + 2 * W ^ b * |v| ^ (-(1 : ℝ)/2) := by
  rw [intervalIntegral.integral_add (strip2_powerIntegrable huv hv a)
    ((strip2_powerIntegrable huv hv (-(3 : ℝ)/2)).const_mul _),
    intervalIntegral.integral_const_mul]
  have h1 := strip2_powerIntegralUpper huv hv (show -1 < a by linarith)
  have h2 := strip2_powerIntegralLowerScale huv hv (show -(3 : ℝ)/2 < -1 by norm_num)
  norm_num at h2
  have h3 := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hW b)
  linarith only [h1, h3]

end CriticalCollapse.RrChainD
