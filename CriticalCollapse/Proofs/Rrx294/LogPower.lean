module

public import CriticalCollapse.Proofs.Rrx294.Parameters

@[expose] public section
namespace CriticalCollapse.Rrx294
open Set

/-- Graph node RR-P, item P3(i):
the sharp logarithm-versus-power constant, valid on the source positive interval. -/
theorem rrP_logPower {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    Real.log (1 / x) ≤ (Real.exp 1 * t)⁻¹ * x ^ (-t) := by
  have h := Real.add_one_le_exp (t * Real.log (1 / x) - 1)
  have heq : Real.exp (t * Real.log (1 / x) - 1) = x ^ (-t) / Real.exp 1 := by
    rw [Real.exp_sub, Real.rpow_def_of_pos hx, Real.log_div one_ne_zero hx.ne', Real.log_one]
    congr 2
    ring
  rw [heq] at h
  have hmul : t * Real.log (1 / x) ≤ x ^ (-t) / Real.exp 1 := by linarith
  have hg : Real.log (1 / x) ≤ (x ^ (-t) / Real.exp 1) / t := by
    exact (le_div_iff₀ ht).2 (by nlinarith only [hmul])
  convert hg using 1
  field_simp

/-- Graph node RR-P, item P3(ii):
the logarithmic factor is absorbed by a positive power with the source constant. -/
theorem rrP_one_add_log_le {y t : ℝ} (hy : 0 < y) (ht : 0 < t) (ht1 : t ≤ 1) :
    1 + Real.log y ≤ t⁻¹ * y ^ t := by
  have h := Real.add_one_le_exp (t * Real.log y)
  have he : Real.exp (t * Real.log y) = y ^ t := by
    rw [Real.rpow_def_of_pos hy]
    congr 1
    ring
  rw [he] at h
  have hg : 1 + Real.log y ≤ y ^ t / t := by
    rw [le_div_iff₀ ht]
    nlinarith only [h, ht1]
  simpa only [div_eq_mul_inv, mul_comm] using hg

/-- Graph node RR-P, item P3(iv):
the real exponential is Lipschitz on each bounded source interval. -/
theorem rrP_exp_sub_one {X M : ℝ} (hXM : |X| ≤ M) :
    |Real.exp X - 1| ≤ Real.exp M * |X| := by
  have hM : 0 ≤ M := (abs_nonneg X).trans hXM
  have hX : X ∈ Icc (-M) M := abs_le.mp hXM
  have h0 : (0 : ℝ) ∈ Icc (-M) M := by constructor <;> linarith
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x (_hx : x ∈ Icc (-M) M) => (Real.hasDerivAt_exp x).hasDerivWithinAt)
    (fun x (hx : x ∈ Icc (-M) M) => by
      simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos x)] using Real.exp_le_exp.mpr hx.2)
    (convex_Icc (-M) M) h0 hX
  simpa only [Real.norm_eq_abs, Real.exp_zero, sub_zero] using h

/-- Graph node RR-P, item P3(iii):
mean-value control of real powers in their exponent, on the source interval. -/
theorem rrP_powerDifference {x a b : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    |x ^ a - x ^ b| ≤ |a - b| * Real.log (1 / x) * max (x ^ a) (x ^ b) := by
  have hlog : |Real.log x| = Real.log (1 / x) := by
    rw [abs_of_nonpos (Real.log_nonpos hx.le hx1), Real.log_div one_ne_zero hx.ne', Real.log_one]
    ring
  have hbound : ∀ z ∈ Icc (min a b) (max a b),
      ‖x ^ z * Real.log x‖ ≤ Real.log (1 / x) * max (x ^ a) (x ^ b) := by
    intro z hz
    have hr : x ^ z ≤ max (x ^ a) (x ^ b) := by
      rcases le_total a b with hab | hba
      · exact (Real.rpow_le_rpow_of_exponent_ge hx hx1 (by simpa [min_eq_left hab] using hz.1)).trans (le_max_left _ _)
      · exact (Real.rpow_le_rpow_of_exponent_ge hx hx1 (by simpa [min_eq_right hba] using hz.1)).trans (le_max_right _ _)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx _), hlog]
    exact mul_le_mul_of_nonneg_right hr (by rw [← hlog]; positivity) |>.trans_eq (mul_comm _ _)
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun z : ℝ => x ^ z) (f' := fun z : ℝ => x ^ z * Real.log x)
    (fun z (_hz : z ∈ Icc (min a b) (max a b)) =>
      by simpa only [id_eq, mul_one, one_mul, mul_comm] using
        ((hasDerivAt_id z).const_rpow hx).hasDerivWithinAt)
    hbound (convex_Icc (min a b) (max a b))
    (show b ∈ Icc (min a b) (max a b) from ⟨min_le_right _ _, le_max_right _ _⟩)
    (show a ∈ Icc (min a b) (max a b) from ⟨min_le_left _ _, le_max_left _ _⟩)
  simpa only [Real.norm_eq_abs, mul_assoc, mul_left_comm, mul_comm] using h

end CriticalCollapse.Rrx294
