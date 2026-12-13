module

public import CriticalCollapse.Proofs.BpChainB.ErrorLinearisation
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
namespace CriticalCollapse.BpChainB
open Set MeasureTheory

/-- BP-PERT-LOC#gronwall-linearisation and BP-PERT-a#absorption,
 :
the mean value bound for the exponential with its precise endpoint constant. -/
theorem exp_difference_le (x y : ℝ) :
    |Real.exp x - Real.exp y| ≤ max (Real.exp x) (Real.exp y) * |x-y| := by
  have h := (convex_Iic (max x y)).norm_image_sub_le_of_norm_deriv_le
    (f := Real.exp) (fun _ _ => Real.differentiableAt_exp)
    (fun t ht => show ‖deriv Real.exp t‖ ≤ Real.exp (max x y) by
      rw [Real.deriv_exp,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr ht)
    (show y ∈ Iic (max x y) from le_max_right _ _)
    (show x ∈ Iic (max x y) from le_max_left _ _)
  have hm : Real.exp (max x y) = max (Real.exp x) (Real.exp y) := by
    rcases le_total x y with hxy | hyx
    · rw [max_eq_right hxy,max_eq_right (Real.exp_le_exp.mpr hxy)]
    · rw [max_eq_left hyx,max_eq_left (Real.exp_le_exp.mpr hyx)]
  simpa only [Real.norm_eq_abs,hm] using h

/-- BP-PERT-a#absorption (3.2),:
positive lapses differ by at most their maximum times their log difference. -/
theorem lapse_difference_le_log {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |a-b| ≤ max a b * |Real.log a - Real.log b| := by
  simpa only [Real.exp_log ha,Real.exp_log hb] using exp_difference_le (Real.log a) (Real.log b)

/-- BP-PERT-LOC#gronwall-linearisation, L.599-604: a product difference
is linear in the factor differences on a bounded set. -/
theorem product_difference_le {a b c d B : ℝ}
    (hb : |b| ≤ B) (hc : |c| ≤ B) :
    |a*b-c*d| ≤ B * (|a-c|+|b-d|) := by
  calc
    _ = |(a-c)*b+c*(b-d)| := by congr 1; ring
    _ ≤ |(a-c)*b|+|c*(b-d)| := abs_add_le _ _
    _ ≤ |a-c| *B+B*|b-d| := by
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hb (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hc (abs_nonneg _))
    _ = _ := by ring

/-- BP-PERT-LOC#gronwall-linearisation, L.599-604: the three-factor
telescoping estimate used in the radius and scalar equations. -/
theorem triple_product_difference_le {a b c d e f B : ℝ} (hB : 0 ≤ B)
    (hb : |b| ≤ B) (hc : |c| ≤ B) (hd : |d| ≤ B) (he : |e| ≤ B) :
    |a*b*c-d*e*f| ≤ B^2 * (|a-d|+|b-e|+|c-f|) := by
  have hde : |d*e| ≤ B^2 := by
    rw [abs_mul,pow_two]
    exact mul_le_mul hd he (abs_nonneg _) hB
  have hab := product_difference_le (a := a) (d := e) hb hd
  calc
    _ = |(a*b-d*e)*c+d*e*(c-f)| := by congr 1; ring
    _ ≤ |(a*b-d*e)*c|+|d*e*(c-f)| := abs_add_le _ _
    _ ≤ (B*(|a-d|+|b-e|))*B+B^2*|c-f| := by
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul hab hc (abs_nonneg _) (by positivity))
        (mul_le_mul_of_nonneg_right hde (abs_nonneg _))
    _ = _ := by ring

/-- BP-PERT-LOC#gronwall-linearisation (R6), L.604-606: dividing a
three-factor difference by a uniformly positive radius preserves linearity. -/
theorem triple_quotient_difference_le {a b c d e f rl r0 rho B : ℝ}
    (hrho : 0 < rho) (hrl : rho ≤ rl) (hr0 : rho ≤ r0) (hB : 0 ≤ B)
    (hb : |b| ≤ B) (hc : |c| ≤ B) (hd : |d| ≤ B)
    (he : |e| ≤ B) (hf : |f| ≤ B) :
    |a*b*c/(2*rl)-d*e*f/(2*r0)| ≤
      (B^2/(2*rho)+B^3/(2*rho^2)) *
        (|a-d|+|b-e|+|c-f|+|rl-r0|) := by
  have ht := triple_product_difference_le (a := a) (f := f) hB hb hc hd he
  have hp := reciprocal_radius_difference (A := a*b*c) (B := d*e*f) hrho hrl hr0
  have hdef : |d*e*f| ≤ B^3 := by
    rw [abs_mul,abs_mul]
    have hh := mul_le_mul (mul_le_mul hd he (abs_nonneg _) hB) hf (abs_nonneg _) (by positivity : 0 ≤ B*B)
    nlinarith only [hh]
  have h1 := div_le_div_of_nonneg_right ht hrho.le
  have h2 := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hdef (abs_nonneg (rl-r0))) (sq_nonneg rho)
  have h := mul_le_mul_of_nonneg_left (hp.trans (add_le_add h1 h2)) (by norm_num : (0 : ℝ) ≤ 1/2)
  have hid : a*b*c/(2*rl)-d*e*f/(2*r0) = (1/2 : ℝ)*(a*b*c/rl-d*e*f/r0) := by ring
  rw [hid,abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 1/2)]
  have hn1 : 0 ≤ B^2/(2*rho) := by positivity
  have hn2 : 0 ≤ B^3/(2*rho^2) := by positivity
  have hc1 := mul_nonneg hn1 (abs_nonneg (rl-r0))
  have hc2 := mul_nonneg hn2 (show 0 ≤ |a-d|+|b-e|+|c-f| by positivity)
  calc
    _ ≤ _ := h
    _ = B^2/(2*rho) * (|a-d|+|b-e|+|c-f|) + B^3/(2*rho^2)*|rl-r0| := by ring
    _ ≤ _ := by nlinarith only [hc1,hc2]

/-- BP-PERT-LOC#gronwall-linearisation, L.604-606: the integral of a
continuous difference inherits a continuous nonnegative majorant. -/
theorem abs_integral_le_weight {a b c : ℝ} {f g : ℝ → ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hbound : ∀ t ∈ Icc a b, |f t| ≤ c*g t) :
    |∫ t in a..b, f t| ≤ c * ∫ t in a..b, g t := by
  calc
    _ ≤ ∫ t in a..b, |f t| := intervalIntegral.abs_integral_le_integral_abs hab
    _ ≤ ∫ t in a..b, c*g t := intervalIntegral.integral_mono_on hab
      (hf.abs.intervalIntegrable_of_Icc hab) ((hg.const_mul c).intervalIntegrable_of_Icc hab) hbound
    _ = _ := intervalIntegral.integral_const_mul _ _

end CriticalCollapse.BpChainB
