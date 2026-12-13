module

public import CriticalCollapse.Proofs.O2Chain.LogBounds

@[expose] public section

namespace CriticalCollapse.O2Chain

/-- Graph nodes O2-M2 and O2-C2w, logarithmic-loss helper (RR-O2 §5.4,
§7.1–7.2): the source weight `1+log(1/x)` is absorbed by a small power
with the explicit factor `θ⁻¹`. -/
theorem o2C2w_logLoss (x θ : ℝ) (hx : 0 < x) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    1 + Real.log (1 / x) ≤ θ⁻¹ * x ^ (-θ) := by
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx (-θ))
  rw [Real.log_rpow hx] at h
  rw [Real.log_div one_ne_zero hx.ne', Real.log_one, zero_sub]
  calc
    1 - Real.log x ≤ x ^ (-θ) / θ := (le_div_iff₀ hθ).mpr (by nlinarith)
    _ = θ⁻¹ * x ^ (-θ) := by ring

/-- Graph node O2-C2w, chart helper (RR-O2 §7.1): converting the primed
log difference to the common chart keeps the explicit large loss `L`. -/
theorem o2C2w_commonChartLog (m m' a L A B ε ell : ℝ)
    (hid : m' = a + L + m) (hL : 0 ≤ L)
    (hm' : |m'| ≤ A * ε * ell) (ha : |a| ≤ B * ε) :
    |m| ≤ A * ε * ell + B * ε + L := by
  have hm : m = m' - a - L := by linarith
  rw [hm]
  calc
    |m' - a - L| ≤ |m' - a| + |L| := abs_sub _ _
    _ ≤ (|m'| + |a|) + L := by rw [abs_of_nonneg hL]; gcongr; exact abs_sub _ _
    _ ≤ _ := by linarith

/-- Graph node O2-C2w, exponentiation helper (RR-O2 §7.1): a bounded
common-chart logarithmic difference gives the corresponding radius-derivative
difference, with no unprimed/primed chart substitution. -/
theorem o2C2w_radiusDifference (d de S : ℝ) (hd : 0 < d) (hde : 0 < de)
    (hS : 0 ≤ S) (hm : |Real.log de - Real.log d| ≤ S) :
    |de - d| ≤ Real.exp S * d * |Real.log de - Real.log d| := by
  have he : de = d * Real.exp (Real.log de - Real.log d) := by
    rw [Real.exp_sub, Real.exp_log hde, Real.exp_log hd]
    field_simp
  have h := mul_le_mul_of_nonneg_left
    (o2M2_expDifference (Real.log de - Real.log d) S hS hm) hd.le
  calc
    |de - d| = d * |Real.exp (Real.log de - Real.log d) - 1| := by
      conv_lhs => rw [he]
      rw [show d * Real.exp (Real.log de - Real.log d) - d =
        d * (Real.exp (Real.log de - Real.log d) - 1) by ring, abs_mul, abs_of_pos hd]
    _ ≤ _ := by nlinarith only [h]

/-- Graph node O2-C2w, exponentiation helper (RR-O2 §7.2): a bounded
logarithmic lapse ratio controls the difference of reciprocal lapses. -/
theorem o2C2w_inverseDifference (γ γe S : ℝ) (hγ : 0 < γ) (hγe : 0 < γe)
    (hS : 0 ≤ S) (hm : |Real.log γe - Real.log γ| ≤ S) :
    |γe⁻¹ - γ⁻¹| ≤ Real.exp S * γ⁻¹ * |Real.log γe - Real.log γ| := by
  have heq : |Real.log γe⁻¹ - Real.log γ⁻¹| = |Real.log γe - Real.log γ| := by
    rw [Real.log_inv, Real.log_inv, neg_sub_neg, abs_sub_comm]
  have h := o2C2w_radiusDifference γ⁻¹ γe⁻¹ S (inv_pos.mpr hγ) (inv_pos.mpr hγe) hS
    (by rwa [heq])
  rwa [heq] at h

end CriticalCollapse.O2Chain
