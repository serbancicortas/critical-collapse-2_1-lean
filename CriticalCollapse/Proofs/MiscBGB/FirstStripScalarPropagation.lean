module

public import CriticalCollapse.Proofs.MiscBGB.StripCalculus

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set MeasureTheory intervalIntegral

/-- First-strip scalar transport (II-F-CLOSE §4.2, equation (4.2.1)).
A reflected characteristic segment is ordered from the observation
point to the matching datum. Divide the integrated radius-weighted
identity by the observation radius lower bound. -/
theorem firstStrip_scalar_propagation {x y U s L M : ℝ} {r f df : ℝ → ℝ}
    (hxy : x ≤ y) (hU : 0 < U) (hL : 0 < L)
    (hLower : L * U ^ (1 / 2 : ℝ) ≤ Real.sqrt (r x))
    (hUpper : Real.sqrt (r y) ≤ M * s ^ (1 / 2 : ℝ))
    (hCont : ContinuousOn (fun t => Real.sqrt (r t) * f t) (Icc x y))
    (hDeriv : ∀ t ∈ Ioo x y, HasDerivWithinAt
      (fun v => Real.sqrt (r v) * f v) (df t) (Ioi t) t)
    (hInt : IntervalIntegrable df volume x y) :
    |f x| ≤ L⁻¹ * (M * (U ^ (-1 / 2 : ℝ) * s ^ (1 / 2 : ℝ)) * |f y| +
      U ^ (-1 / 2 : ℝ) * ∫ t in x..y, |df t|) := by
  have hvar := variation_le_integral hxy hCont hDeriv hInt
  have htri := abs_add_le (Real.sqrt (r x) * f x - Real.sqrt (r y) * f y)
    (Real.sqrt (r y) * f y)
  rw [sub_add_cancel, abs_sub_comm] at htri
  simp only [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at htri
  have hB : L * U ^ (1 / 2 : ℝ) * |f x| ≤
      M * s ^ (1 / 2 : ℝ) * |f y| + ∫ t in x..y, |df t| := by
    have hlo := mul_le_mul_of_nonneg_right hLower (abs_nonneg (f x))
    have hup := mul_le_mul_of_nonneg_right hUpper (abs_nonneg (f y))
    linarith only [hlo, hup, htri, hvar]
  have hcancel : U ^ (-1 / 2 : ℝ) * U ^ (1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add hU]
    norm_num
  have hmult := mul_le_mul_of_nonneg_left hB
    (show 0 ≤ L⁻¹ * U ^ (-1 / 2 : ℝ) by positivity)
  convert hmult using 1
  · rw [show L⁻¹ * U ^ (-1 / 2 : ℝ) * (L * U ^ (1 / 2 : ℝ) * |f x|) =
        (L⁻¹ * L) * (U ^ (-1 / 2 : ℝ) * U ^ (1 / 2 : ℝ)) * |f x| by ring,
      inv_mul_cancel₀ hL.ne', hcancel, one_mul, one_mul]
  · ring

/-- First-strip scalar transport (II-F-CLOSE §4.2).
The exact scalar transport equation gives the one-sided derivative of
the radius-weighted unknown. This applies to either characteristic
direction and with the sign of the derivatives in the chosen chart. -/
theorem firstStrip_sqrt_transport {D : Set ℝ} {f r : ℝ → ℝ}
    {x df dr F : ℝ} (hr : 0 < r x)
    (hR : HasDerivWithinAt r dr D x) (hf : HasDerivWithinAt f df D x)
    (hEq : 2 * df + dr / r x * f x = F) :
    HasDerivWithinAt (fun t => Real.sqrt (r t) * f t)
      (Real.sqrt (r x) / 2 * F) D x := by
  have hsqrt : Real.sqrt (r x) ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  convert ((hR.sqrt hr.ne').mul hf) using 1
  rw [← hEq]
  field_simp [hsqrt, hr.ne']
  rw [Real.sq_sqrt hr.le]
  ring

/-- First-strip scalar transport (II-F-CLOSE §4.5, integrating factor).
After reflection in the incoming coordinate the observation is at the
right endpoint. The radius ratio acts on the left matching datum, and
the radius inverse half power acts on the integrated forcing. -/
theorem firstStrip_scalar_propagation_right {x y U s L M : ℝ} {r f df : ℝ → ℝ}
    (hxy : x ≤ y) (hU : 0 < U) (hL : 0 < L)
    (hLower : L * U ^ (1 / 2 : ℝ) ≤ Real.sqrt (r y))
    (hUpper : Real.sqrt (r x) ≤ M * s ^ (1 / 2 : ℝ))
    (hCont : ContinuousOn (fun t => Real.sqrt (r t) * f t) (Icc x y))
    (hDeriv : ∀ t ∈ Ioo x y, HasDerivWithinAt
      (fun v => Real.sqrt (r v) * f v) (df t) (Ioi t) t)
    (hInt : IntervalIntegrable df volume x y) :
    |f y| ≤ L⁻¹ * (M * (U ^ (-1 / 2 : ℝ) * s ^ (1 / 2 : ℝ)) * |f x| +
      U ^ (-1 / 2 : ℝ) * ∫ t in x..y, |df t|) := by
  have hvar := variation_le_integral hxy hCont hDeriv hInt
  have htri := abs_add_le (Real.sqrt (r y) * f y - Real.sqrt (r x) * f x)
    (Real.sqrt (r x) * f x)
  rw [sub_add_cancel] at htri
  simp only [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at htri
  have hB : L * U ^ (1 / 2 : ℝ) * |f y| ≤
      M * s ^ (1 / 2 : ℝ) * |f x| + ∫ t in x..y, |df t| := by
    have hlo := mul_le_mul_of_nonneg_right hLower (abs_nonneg (f y))
    have hup := mul_le_mul_of_nonneg_right hUpper (abs_nonneg (f x))
    linarith only [hlo, hup, htri, hvar]
  have hcancel : U ^ (-1 / 2 : ℝ) * U ^ (1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add hU]
    norm_num
  have hmult := mul_le_mul_of_nonneg_left hB
    (show 0 ≤ L⁻¹ * U ^ (-1 / 2 : ℝ) by positivity)
  convert hmult using 1
  · rw [show L⁻¹ * U ^ (-1 / 2 : ℝ) * (L * U ^ (1 / 2 : ℝ) * |f y|) =
        (L⁻¹ * L) * (U ^ (-1 / 2 : ℝ) * U ^ (1 / 2 : ℝ)) * |f y| by ring,
      inv_mul_cancel₀ hL.ne', hcancel, one_mul, one_mul]
  · ring

end CriticalCollapse.MiscBGB
