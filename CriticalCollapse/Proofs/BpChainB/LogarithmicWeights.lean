module

public import CriticalCollapse.Proofs.BpChainB.TermIAnalysis
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
namespace CriticalCollapse.BpChainB
open Set MeasureTheory

/-- BP-PERT-b#terms,: the exact incoming
reciprocal integral on the negative source cone is log(U/|u|). -/
theorem incoming_reciprocal_integral {u0 u : ℝ} (hu : u ∈ Ico u0 0) :
    (∫ t in u0..u, |t|⁻¹) = Real.log (|u0|/|u|) := by
  have hu0 : u0 < 0 := hu.1.trans_lt hu.2
  calc
    _ = ∫ t in u0..u, -t⁻¹ := by
      apply intervalIntegral.integral_congr
      intro t ht
      have ht' : t ∈ Icc u0 u := by simpa only [uIcc_of_le hu.1] using ht
      dsimp only
      rw [abs_of_neg (ht'.2.trans_lt hu.2),inv_neg]
    _ = -Real.log (u/u0) := by rw [intervalIntegral.integral_neg,integral_inv_of_neg hu0 hu.2]
    _ = Real.log (|u0|/|u|) := by
      rw [abs_of_neg hu0,abs_of_neg hu.2,neg_div_neg_eq,Real.log_div hu0.ne hu.2.ne,
        Real.log_div hu.2.ne hu0.ne]
      ring

/-- BP-PERT-b#terms,: P1 controls the
incoming logarithm at a positive source height. -/
theorem source_logarithm_bound {p : ℕ} {U z v : ℝ}
    (hU : 0 < U) (hz : 0 < z) (hv : 0 < v) (hP1 : v^p ≤ z) :
    Real.log (U/z) ≤ max 0 (Real.log U) + p*Real.log (1/v) := by
  have hlog := Real.log_le_log (pow_pos hv p) hP1
  rw [Real.log_pow] at hlog
  rw [Real.log_div hU.ne' hz.ne',one_div,Real.log_inv]
  linarith only [hlog,le_max_right 0 (Real.log U)]

/-- BP-PERT-b#terms,: the exact
uniform logarithmic loss bound used in Term II, including v=0. -/
theorem source_logarithmic_loss {v : ℝ} (hv : 0 ≤ v) :
    v^(2/5 : ℝ)*Real.log (1/v) ≤ (92/100 : ℝ) := by
  rcases eq_or_lt_of_le hv with rfl | hv
  · norm_num
  have h := Real.mul_exp_neg_le_exp_neg_one (-(2/5 : ℝ)*Real.log v)
  have he : Real.exp (-(-(2/5 : ℝ)*Real.log v)) = v^(2/5 : ℝ) := by
    rw [Real.rpow_def_of_pos hv]
    congr 1
    ring
  rw [he] at h
  have hnum : Real.exp (-1) ≤ (46/125 : ℝ) := by
    rw [Real.exp_neg]
    rw [inv_eq_one_div]
    apply (div_le_iff₀ (Real.exp_pos 1)).mpr
    have he1 := Real.exp_one_gt_d9
    nlinarith only [he1]
  rw [one_div,Real.log_inv]
  nlinarith only [h,hnum]

/-- BP-PERT-b#terms,: the complete
logarithmic weight reduction in Piece A of Term II. -/
theorem termII_logarithmic_power {p : ℕ} {v a : ℝ}
    (hv : 0 ≤ v) (hv1 : v ≤ 1) (ha : 0 ≤ a) :
    v^(17/5 : ℝ)*(a+p*Real.log (1/v)) ≤ v^3*(a+p) := by
  have hs := source_logarithmic_loss hv
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hvpow : v^(2/5 : ℝ) ≤ 1 := Real.rpow_le_one hv hv1 (by norm_num)
  have hpow : v^(17/5 : ℝ) = v^3*v^(2/5 : ℝ) := by
    rw [← Real.rpow_natCast v 3]
    change v^(17/5 : ℝ) = v^(3 : ℝ)*v^(2/5 : ℝ)
    rw [← Real.rpow_add' hv (by norm_num : (3 : ℝ)+2/5 ≠ 0)]
    norm_num
  rw [hpow]
  have h1 := mul_le_mul_of_nonneg_left hvpow ha
  have h2 := mul_le_mul_of_nonneg_left hs hp
  have hh : v^(2/5 : ℝ)*(a+p*Real.log (1/v)) ≤ a+p := by
    nlinarith only [h1,h2]
  have hm := mul_le_mul_of_nonneg_left hh (pow_nonneg hv 3)
  simpa only [mul_assoc] using hm

end CriticalCollapse.BpChainB
