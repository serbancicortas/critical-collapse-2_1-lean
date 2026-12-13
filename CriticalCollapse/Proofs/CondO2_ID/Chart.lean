module

public import CriticalCollapse.Proofs.O2Chain.StripGeometry
public import CriticalCollapse.Proofs.O2Chain.MatchingPrefactor

@[expose] public section

namespace CriticalCollapse.Cond

open O2Chain

set_option autoImplicit false

theorem o2Id_chartLog_distinctDomains {D Db : Set (ℝ × ℝ)}
    {R Rb : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {n m c ε : ℝ}
    (hn : 0 < n) (hm : 0 < m) (hv : p.2 < 0)
    (hR : 0 < partialV D R p) (hRb : 0 < partialV Db Rb p) :
    Real.log (chartVPartial m (((1 - ε) * c) ^ 2) D R p) -
        Real.log (chartVPartial n (c ^ 2) Db Rb p) =
      Real.log (m / n) + ε * (2 - ε) * c ^ 2 * Real.log (1 / |p.2|) +
        (Real.log (partialV D R p) - Real.log (partialV Db Rb p)) := by
  have hv' : 0 < |p.2| := abs_pos.mpr hv.ne
  have hlog (j k a : ℝ) (hj : 0 < j) (ha : 0 < a) :
      Real.log (2 * j * |p.2| ^ k * a) =
        Real.log 2 + Real.log j + k * Real.log |p.2| + Real.log a := by
    have h2j : 0 < 2 * j := by positivity
    have hk := Real.rpow_pos_of_pos hv' k
    rw [Real.log_mul (mul_pos h2j hk).ne' ha.ne', Real.log_mul h2j.ne' hk.ne',
      Real.log_rpow hv', Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hj.ne']
  unfold chartVPartial
  rw [hlog m _ _ hm hR, hlog n _ _ hn hRb, Real.log_div hm.ne' hn.ne',
    one_div, Real.log_inv]
  ring

/-- The change of matching coefficient contributes only a uniform linear term. -/
theorem o2Id_coefficientLog (n : ℕ) (hn : 4 ≤ n) {c Λ ε : ℝ}
    (hΛ : Λ < 0) (hc : c ^ 2 = 1 - 1 / (2 * (n : ℝ)))
    (hε : 0 ≤ ε) (hεHalf : ε ≤ 1 / 2) :
    |Real.log ((Riid288.curveK ((1 - ε) * c) Λ) ^ (((1 - ε) * c) ^ 2 - c ^ 2))| ≤
      (10 * (Real.log 4 + |Real.log (|Λ|)|)) * ε := by
  have hc1 := (o2J2_positiveGap n hn c hc).2.1.le
  have hmult : 0 ≤ ε * (2 - ε) := mul_nonneg hε (by linarith)
  have hpow : |((1 - ε) * c) ^ 2 - c ^ 2| ≤ 2 * ε := by
    rw [show ((1 - ε) * c) ^ 2 - c ^ 2 = -(ε * (2 - ε) * c ^ 2) by ring,
      abs_neg, abs_of_nonneg (mul_nonneg hmult (sq_nonneg _))]
    exact (mul_le_of_le_one_right hmult hc1).trans (by nlinarith [sq_nonneg ε])
  rw [Real.log_rpow (Riid288.curveK_pos _ hΛ), abs_mul]
  calc
    _ ≤ (2 * ε) * (5 * (Real.log 4 + |Real.log (|Λ|)|)) :=
      mul_le_mul hpow (o2C2w_curveLogBound n hn c Λ ε hΛ hc hε hεHalf)
        (abs_nonneg _) (by positivity)
    _ = _ := by ring

/-- The printed quotient identity at points where the two characteristic integrals are positive. -/
theorem o2Id_interiorQuotient {K b v c ε iε ib : ℝ}
    (hK : 0 < K) (hb : 0 < |b|)
    (hcurve : |v| = K * |b| ^ (((1 - ε) * c) ^ 2 + 2))
    (hiε : 0 < iε) (hib : 0 < ib) :
    (|b| ^ (-(((1 - ε) * c) ^ 2 * (((1 - ε) * c) ^ 2 + 2))) * iε) /
        (|b| ^ (-(c ^ 2 * (((1 - ε) * c) ^ 2 + 2))) * ib) =
      Real.exp (-(ε * (2 - ε) * c ^ 2 * Real.log (1 / |v|)) +
        Real.log (K ^ (((1 - ε) * c) ^ 2 - c ^ 2) * (iε / ib))) := by
  have hl := Real.log_mul hK.ne'
    (Real.rpow_pos_of_pos hb (((1 - ε) * c) ^ 2 + 2)).ne'
  rw [← hcurve, Real.log_rpow hb] at hl
  apply Real.log_injOn_pos
  · exact div_pos (mul_pos (Real.rpow_pos_of_pos hb _) hiε)
      (mul_pos (Real.rpow_pos_of_pos hb _) hib)
  · exact Real.exp_pos _
  rw [Real.log_exp,
    Real.log_div (mul_ne_zero (Real.rpow_pos_of_pos hb _).ne' hiε.ne')
      (mul_ne_zero (Real.rpow_pos_of_pos hb _).ne' hib.ne'),
    Real.log_mul (Real.rpow_pos_of_pos hb _).ne' hiε.ne',
    Real.log_mul (Real.rpow_pos_of_pos hb _).ne' hib.ne',
    Real.log_mul (Real.rpow_pos_of_pos hK _).ne' (div_pos hiε hib).ne',
    Real.log_div hiε.ne' hib.ne', Real.log_rpow hb, Real.log_rpow hb, Real.log_rpow hK,
    one_div, Real.log_inv, hl]
  ring

end CriticalCollapse.Cond
