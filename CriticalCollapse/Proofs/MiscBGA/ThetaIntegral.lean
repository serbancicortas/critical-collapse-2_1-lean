module

public import CriticalCollapse.Proofs.MiscBGA.ThetaLog
public import CriticalCollapse.Proofs.MiscBGA.ThetaWeights

@[expose] public section
namespace CriticalCollapse.MiscBGA
open Set MeasureTheory

/-- : the logarithmic source weight
on the positive variable s=|u'|. -/
noncomputable def thetaEll (s : ℝ) : ℝ := 1 + Real.log (1 / s)

/-- Graph node BTHETA,: the middle background
factor cancels the two powers of X' on both sides of X'=Y. -/
theorem btheta_middleCancellation {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    (x + y) * x * min 1 ((y / x) ^ 2) ≤ 2 * y ^ 2 := by
  by_cases h : x ≤ y
  · have hm := min_le_left (1 : ℝ) ((y / x) ^ 2)
    calc
      _ ≤ (x + y) * x := by nlinarith [mul_nonneg (by positivity : 0 ≤ (x+y)*x) (sub_nonneg.mpr hm)]
      _ ≤ 2 * y ^ 2 := by nlinarith
  · have hxy : y ≤ x := (lt_of_not_ge h).le
    calc
      _ ≤ (x + y) * x * ((y / x) ^ 2) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ ≤ (2 * x) * x * ((y / x) ^ 2) := by gcongr; linarith
      _ = 2 * y ^ 2 := by field_simp

/-- Graph node BTHETA,: the log at a smaller
scale is controlled relative to the upper scale. -/
theorem btheta_logScale {s U t : ℝ} (hs : 0 < s) (hsU : s ≤ U)
    (hU1 : U ≤ 1) (ht : 0 < t) :
    thetaEll s ≤ (1 + t⁻¹) * thetaEll U * U ^ t * s ^ (-t) := by
  have hU : 0 < U := hs.trans_le hsU
  have hratio : 1 ≤ (U / s) ^ t :=
    Real.one_le_rpow (by rw [le_div_iff₀ hs]; simpa using hsU) ht.le
  have hlog := Real.log_le_rpow_div (show 0 ≤ U / s by positivity) ht
  have hell : 1 ≤ thetaEll U := by
    dsimp [thetaEll]
    have := Real.log_nonneg (show 1 ≤ 1 / U by rw [le_div_iff₀ hU]; simpa using hU1)
    linarith
  have he : thetaEll s = thetaEll U + Real.log (U / s) := by
    simp only [thetaEll, Real.log_div (by norm_num : (1:ℝ) ≠ 0) hs.ne',
      Real.log_div (by norm_num : (1:ℝ) ≠ 0) hU.ne', Real.log_div hU.ne' hs.ne',
      Real.log_one]
    ring
  have hp : (U / s) ^ t = U ^ t * s ^ (-t) := by
    rw [Real.div_rpow hU.le hs.le, Real.rpow_neg hs.le, div_eq_mul_inv]
  rw [he, mul_assoc ((1+t⁻¹)*thetaEll U), ← hp]
  have hit : 0 ≤ t⁻¹ := inv_nonneg.mpr ht.le
  have hmul := mul_nonneg (sub_nonneg.mpr hell) (show 0 ≤ (U/s)^t by positivity)
  have heprod := mul_le_mul_of_nonneg_right hratio (show 0 ≤ thetaEll U by linarith)
  have hmuli := mul_nonneg hmul hit
  simp only [div_eq_mul_inv] at *
  nlinarith

/-- Graph node BTHETA,: integrate a power against
the source logarithm, retaining the log only at the upper endpoint. -/
theorem btheta_powerLogIntegral {a U p t : ℝ} (ha : 0 < a) (haU : a ≤ U)
    (hU1 : U ≤ 1) (ht : 0 < t) (hp : 0 < p + 1 - t) :
    (∫ s in a..U, s ^ p * thetaEll s) ≤
      (1 + t⁻¹) * thetaEll U * U ^ (p + 1) / (p + 1 - t) := by
  have hU : 0 < U := ha.trans_le haU
  have hn : (0:ℝ) ∉ uIcc a U := by rw [uIcc_of_le haU]; intro h; linarith [h.1]
  have hell : 0 ≤ thetaEll U := by
    have := Real.log_nonneg (show 1 ≤ 1/U by rw [le_div_iff₀ hU]; simpa using hU1)
    dsimp [thetaEll]; linarith
  let K := (1 + t⁻¹) * thetaEll U * U ^ t
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hf : IntervalIntegrable (fun s => s ^ p * thetaEll s) volume a U := by
    apply ContinuousOn.intervalIntegrable
    have hne : ∀ x ∈ uIcc a U, x ≠ 0 := by
      intro x hx
      rw [uIcc_of_le haU] at hx
      exact (ha.trans_le hx.1).ne'
    have hr : ContinuousOn (fun s : ℝ => s ^ p) (uIcc a U) := by
      intro s hs
      exact (Real.continuousAt_rpow_const s p (Or.inl (hne s hs))).continuousWithinAt
    exact hr.mul
      (continuousOn_const.add ((continuousOn_const.div continuousOn_id hne).log
        (by intro x hx; exact div_ne_zero one_ne_zero (hne x hx))))
  have hg : IntervalIntegrable (fun s => K * s ^ (p - t)) volume a U :=
    (intervalIntegral.intervalIntegrable_rpow (Or.inr hn)).const_mul K
  have hm := intervalIntegral.integral_mono_on haU hf hg (fun s hs => by
    have hs0 : 0 < s := ha.trans_le hs.1
    have hb := btheta_logScale hs0 hs.2 hU1 ht
    calc
      s^p * thetaEll s ≤ s^p * ((1+t⁻¹)*thetaEll U*U^t*s^(-t)) := by gcongr
      _ = K * s^(p-t) := by
        rw [show p-t=p+(-t) by ring, Real.rpow_add hs0]
        ring)
  have he : (∫ s in a..U, K * s ^ (p-t)) =
      K * (U^(p+1-t)-a^(p+1-t)) / (p+1-t) := by
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨by linarith, hn⟩)]
    rw [show p-t+1=p+1-t by ring]
    ring
  rw [he] at hm
  calc
    _ ≤ K * U^(p+1-t) / (p+1-t) := by
      apply hm.trans
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (sub_le_self _ (Real.rpow_nonneg ha.le _)) hK) hp.le
    _ = (1+t⁻¹)*thetaEll U*U^(p+1)/(p+1-t) := by
      dsimp [K]
      rw [mul_assoc ((1+t⁻¹)*thetaEll U), ← Real.rpow_add hU,
        show t+(p+1-t)=p+1 by ring]

/-- Graph node BTHETA,: combine the
three source terms against the full rational weight. The indicator
remainder is bounded using the saturated estimate only where it is present. -/
theorem btheta_weightEnvelope {X x y s A B R : ℝ}
    (hX : 0 < X) (hx : 0 < x) (hy : 0 ≤ y) (hs : 0 < s)
    (hxX : x ≤ X) (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 ≤ R) :
    ((x+y)*x/((X+y)^2*s)) *
      (A + B * min 1 ((y/x)^2) + if y < x then x⁻¹^2 * R else 0) ≤
      x/(X*s)*A + 2*y^2/(X^2*s)*B + 2/(X^2*s)*R := by
  let w := (x+y)*x/((X+y)^2*s)
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hXY : 0 < X+y := by positivity
  have h1 := btheta_weight_all hX hx.le hy hs hxX
  have h2 : w * min 1 ((y/x)^2) ≤ 2*y^2/(X^2*s) := by
    calc
      _ = ((x+y)*x*min 1 ((y/x)^2))/((X+y)^2*s) := by ring
      _ ≤ 2*y^2/((X+y)^2*s) :=
        div_le_div_of_nonneg_right (btheta_middleCancellation hx hy) (by positivity)
      _ ≤ 2*y^2/(X^2*s) := by gcongr; linarith
  have h3 : w * (if y < x then x⁻¹^2 * R else 0) ≤ 2/(X^2*s)*R := by
    split_ifs with h
    · have hs := btheta_weight_saturated hX hx.le hy hs h.le
      calc
        _ ≤ (2*x^2/(X^2*s)) * (x⁻¹^2*R) := by gcongr
        _ = 2/(X^2*s)*R := by field_simp
    · simp only [mul_zero]
      positivity
  have ha := mul_le_mul_of_nonneg_right h1 hA
  have hb := mul_le_mul_of_nonneg_right h2 hB
  dsimp only [w] at *
  nlinarith

end CriticalCollapse.MiscBGA
