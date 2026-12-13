module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.MiscBGA
open Set MeasureTheory

/-- Helper for Graph node BTHETA:
the source logarithmic weight is bounded by a small power with a constant
depending on theta alone, before epsilon and the cone are chosen. -/
theorem btheta_logWeight {U theta : ℝ} (hU : 0 < U) (hU1 : U ≤ 1)
    (ht : 0 < theta) :
    1 + Real.log (1 / U) ≤ (1 + theta⁻¹) * U ^ (-theta) := by
  have hlog := Real.log_le_rpow_div (show 0 ≤ U⁻¹ by positivity) ht
  rw [Real.inv_rpow hU.le, ← Real.rpow_neg hU.le] at hlog
  have hpower : 1 ≤ U ^ (-theta) := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_ge hU hU1 (by linarith : -theta ≤ 0)
  simp only [div_eq_mul_inv, one_mul] at *
  nlinarith

/-- Helper for Graph node BTHETA:
the only scale-invariant logarithmic integral is paid for by a^(-theta).
The estimate is uniform over every upper endpoint b >= a. -/
theorem btheta_logIntegral {ell : ℝ → ℝ} {a b theta C : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (ht : 0 < theta) (hC : 0 ≤ C)
    (hf : IntervalIntegrable (fun s => s⁻¹ * ell s) volume a b)
    (hell : ∀ s ∈ Icc a b, ell s ≤ C * s ^ (-theta)) :
    (∫ s in a..b, s⁻¹ * ell s) ≤ C * a ^ (-theta) / theta := by
  have hb : 0 < b := ha.trans_le hab
  have hnot : (0 : ℝ) ∉ Set.uIcc a b := by
    rw [uIcc_of_le hab]
    intro h
    linarith [h.1]
  have hpi : IntervalIntegrable (fun s : ℝ => C * s ^ (-1 - theta)) volume a b :=
    (intervalIntegral.intervalIntegrable_rpow (Or.inr hnot)).const_mul C
  have hmajor : ∀ s ∈ Icc a b, s⁻¹ * ell s ≤ C * s ^ (-1 - theta) := by
    intro s hs
    have hs0 : 0 < s := ha.trans_le hs.1
    calc
      _ ≤ s⁻¹ * (C * s ^ (-theta)) :=
        mul_le_mul_of_nonneg_left (hell s hs) (by positivity)
      _ = C * s ^ (-1 - theta) := by
        rw [show -1 - theta = (-1 : ℝ) + (-theta) by ring,
          Real.rpow_add hs0, Real.rpow_neg_one]
        ring
  have hm := intervalIntegral.integral_mono_on hab hf hpi hmajor
  have heq : (∫ s in a..b, C * s ^ (-1 - theta)) =
      C * a ^ (-theta) / theta - C * b ^ (-theta) / theta := by
    rw [intervalIntegral.integral_const_mul,
      integral_rpow (r := -1 - theta) (Or.inr ⟨by linarith, hnot⟩),
      show -1 - theta + 1 = -theta by ring, div_neg]
    ring
  rw [heq] at hm
  have hp : 0 ≤ C * b ^ (-theta) / theta := by positivity
  linarith

end CriticalCollapse.MiscBGA
