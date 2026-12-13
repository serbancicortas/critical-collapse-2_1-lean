module

public import CriticalCollapse.Proofs.O2Chain.QuotientSource

@[expose] public section

namespace CriticalCollapse.O2Chain

/-- Graph node O2-D2 (RR-63D-64C1 §§3.4–3.6): the mixed cubic
monomial is paid for by the linear-source and cubic-source envelopes. -/
theorem o2D2_cubicMixed {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * b ^ 2 ≤ a ^ 2 * b + b ^ 3 := by
  have hh := mul_nonneg hb (sq_nonneg (a - b))
  nlinarith [mul_nonneg ha (sq_nonneg b), mul_nonneg (sq_nonneg a) hb]

/-- Graph node O2-D2 (RR-63D-64C1 §§3.4–3.6): preserve the refined
loss through the cubic source. Only l multiplies the ordinary a^3 term;
the larger loss m occurs on the summable J2 and J3 second-part terms.
Here a=s^(-1), b=|v|^(-1/2)s^(-1/2)min(1,Y/T), and G=gamma r^2. -/
theorem o2D2_refinedCubicProduct {a b l m G : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 0 ≤ l) (hlm : l ≤ m)
    (hG : 0 ≤ G) (hG1 : G ≤ 1) :
    G * (l * a + m * b) * (a + b) ^ 2 ≤
      l * a ^ 3 + 6 * m * a ^ 2 * b + 4 * m * G * b ^ 3 := by
  have hm : 0 ≤ m := hl.trans hlm
  have h1 : G * l * a ^ 3 ≤ l * a ^ 3 := by
    nlinarith [mul_le_mul_of_nonneg_right hG1 (show 0 ≤ l * a ^ 3 by positivity)]
  have h2 : G * (2 * l + m) * a ^ 2 * b ≤ 3 * m * a ^ 2 * b := by
    have hc : G * (2 * l + m) ≤ 3 * m :=
      (mul_le_of_le_one_left (by positivity) hG1).trans (by linarith)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc (sq_nonneg a)) hb
  have h3 : G * (l + 2 * m) * a * b ^ 2 ≤
      3 * m * a ^ 2 * b + 3 * m * G * b ^ 3 := by
    have hc : G * (l + 2 * m) ≤ 3 * m * G := by nlinarith
    calc
      _ ≤ (3 * m * G) * (a * b ^ 2) := by
        nlinarith [mul_le_mul_of_nonneg_right hc (show 0 ≤ a * b ^ 2 by positivity)]
      _ ≤ (3 * m * G) * (a ^ 2 * b + b ^ 3) :=
        mul_le_mul_of_nonneg_left (o2D2_cubicMixed ha hb) (by positivity)
      _ ≤ 3 * m * a ^ 2 * b + 3 * m * G * b ^ 3 := by
        nlinarith [mul_le_mul_of_nonneg_right hG1 (show 0 ≤ 3 * m * a ^ 2 * b by positivity)]
  nlinarith only [h1, h2, h3]

/-- Graph node O2-D2 (RR-63D-64C1 §§3.2,3.5): the genuine scaling
error and coefficient error obey the same refined envelope as the cubic
difference, without giving the borderline ordinary term a V loss. -/
theorem o2D2_refinedCubicErrors {a b l m G : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 0 ≤ l) (hlm : l ≤ m)
    (hG : 0 ≤ G) (hG1 : G ≤ 1) :
    G * ((l * a + m * b) * (a + b) ^ 2 + l * (a + b) ^ 3) ≤
      2 * l * a ^ 3 + 12 * m * a ^ 2 * b + 8 * m * G * b ^ 3 := by
  have hcoeff : l * (a + b) ≤ l * a + m * b := by
    nlinarith [mul_le_mul_of_nonneg_right hlm hb]
  have hh := o2D2_refinedCubicProduct ha hb hl hlm hG hG1
  have he : l * (a + b) ^ 3 ≤ (l * a + m * b) * (a + b) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hcoeff (sq_nonneg (a + b))]
  have heG := mul_le_mul_of_nonneg_left he hG
  nlinarith only [hh, heG]

end CriticalCollapse.O2Chain
