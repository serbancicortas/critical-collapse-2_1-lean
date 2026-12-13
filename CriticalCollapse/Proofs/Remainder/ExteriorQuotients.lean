module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.Remainder
open Set

/-- EXT-BD2 (EXTE-CLOSE L261–270): quotient telescoping at
the same outgoing label, including the scalar (1-epsilon) factor.
Only lower denominator bounds are used, so a small relative error
is not assumed. -/
theorem exterior_quotient_difference {r rE L A AE t B dA dr : ℝ}
    (hL : 0 < L) (hr : L ≤ r) (hrE : L ≤ rE) (ht : |t| ≤ 1)
    (hB : 0 ≤ B) (hdA : 0 ≤ dA) (hdr : 0 ≤ dr)
    (hA : |A| ≤ B) (hDA : |AE-t*A| ≤ dA) (hDr : |rE-r| ≤ dr) :
    |AE/rE-t*(A/r)| ≤ dA/L+B*dr/L^2 := by
  have hr0 := hL.trans_le hr
  have hrE0 := hL.trans_le hrE
  have he : AE/rE-t*(A/r) = (AE-t*A)/rE+t*A*(r-rE)/(rE*r) := by
    field_simp
    ring
  have hn : |t*A| ≤ B := by
    rw [abs_mul]
    exact (mul_le_mul ht hA (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
  have hDr' : |r-rE| ≤ dr := by rwa [abs_sub_comm]
  rw [he]
  calc _ ≤ |(AE-t*A)/rE|+|t*A*(r-rE)/(rE*r)| := abs_add_le _ _
       _ ≤ dA/L+B*dr/L^2 := by
         rw [abs_div,abs_div,abs_mul (t*A),abs_of_pos hrE0,abs_of_pos (mul_pos hrE0 hr0)]
         apply add_le_add
         · exact div_le_div₀ hdA hDA hL hrE
         · apply div_le_div₀ (mul_nonneg hB hdr)
             (mul_le_mul hn hDr' (abs_nonneg _) hB) (sq_pos_of_pos hL)
           simpa only [pow_two] using mul_le_mul hrE hr hL.le hrE0.le

/-- EXT-BD2 (EXTE-CLOSE L267–270): every inverse denominator
power used by the two radial quotient formulas is Lipschitz on a
positive-radius interval. The bound is uniform before both radii. -/
theorem exterior_inverse_power_difference {L r rE d : ℝ} (hL : 0 < L)
    (hr : L ≤ r) (hrE : L ≤ rE) (_hd : 0 ≤ d) (hDr : |rE-r| ≤ d)
    (k : ℕ) :
    |rE^(-(k:ℝ))-r^(-(k:ℝ))| ≤ (k:ℝ)*L^(-(k:ℝ)-1)*d := by
  let J := Icc L (max r rE)
  have hpos : ∀ z ∈ J, 0 < z := fun z hz => hL.trans_le hz.1
  have hder : ∀ z ∈ J, HasDerivWithinAt (fun x : ℝ => x^(-(k:ℝ)))
      (-(k:ℝ)*z^(-(k:ℝ)-1)) J z := by
    intro z hz
    exact (Real.hasDerivAt_rpow_const (Or.inl (hpos z hz).ne')).hasDerivWithinAt
  have hbound : ∀ z ∈ J, ‖-(k:ℝ)*z^(-(k:ℝ)-1)‖ ≤
      (k:ℝ)*L^(-(k:ℝ)-1) := by
    intro z hz
    simp only [Real.norm_eq_abs,abs_mul,abs_neg,abs_of_nonneg (show (0:ℝ) ≤ (k:ℝ) from Nat.cast_nonneg k),
      abs_of_nonneg (Real.rpow_nonneg (hpos z hz).le _)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (z := -(k:ℝ)-1) hL hz.1
      (by linarith [show (0:ℝ) ≤ (k:ℝ) from Nat.cast_nonneg k])) (Nat.cast_nonneg _)
  have H := (convex_Icc L (max r rE)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hder hbound (show rE ∈ J from ⟨hrE,le_max_right _ _⟩)
    (show r ∈ J from ⟨hr,le_max_left _ _⟩)
  simp only [Real.norm_eq_abs] at H
  have hDr' : |r-rE| ≤ d := by rwa [abs_sub_comm]
  simpa only [abs_sub_comm] using H.trans (mul_le_mul_of_nonneg_left hDr' (by positivity))

end CriticalCollapse.Remainder
