module

public import CriticalCollapse.Proofs.O2Chain.StripGeometry
public import CriticalCollapse.Proofs.O2Chain.LapseMass

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set MeasureTheory

/-- Graph node O2-A3 (RR-O2 §6.2, long saturated interval):
a cone cutoff fixed before epsilon makes the actual matching endpoint
satisfy |u_Ceps(v)| <= |u|/2 whenever Y<=X. No endpoint separation
assumption is imposed. The proof uses the exact source curve and the
uniform bound on its coefficient from the landed curve formulas. -/
theorem o2A3_saturatedCurve
    (n : ℕ) (hn : 4 ≤ n) (c Λ : ℝ) (hΛ : Λ < 0)
    (hc : c ^ 2 = 1 - 1 / (2 * (n : ℝ))) :
    ∃ U > 0, ∀ u ∈ Ico (-U) 0, ∀ ε ∈ Ioc 0 (1 / 2 : ℝ),
      ∀ v : ℝ, v < 0 → |v| ^ (c ^ 2) ≤ |u| ^ (c ^ 2 + 2) →
        0 < |uCurve ((1 - ε) * c) Λ v| ∧
        |uCurve ((1 - ε) * c) Λ v| ≤ |u| / 2 := by
  let q := c ^ 2
  let T := 5 * (Real.log 4 + |Real.log (|Λ|)|)
  have hq := o2J2_positiveGap n hn c hc
  have hq0 : 0 < q := by dsimp [q]; linarith [hq.1]
  have hq1 : q < 1 := hq.2.1
  have hd : 0 < 1 - q := by linarith
  let U := min (1 / 2) (Real.exp (-(T + 3 * Real.log 2) / (1 - q)))
  refine ⟨U, lt_min (by norm_num) (Real.exp_pos _), ?_⟩
  intro u hu ε hε v hv hYX
  have hu0 : 0 < |u| := abs_pos.mpr hu.2.ne
  have hv0 : 0 < |v| := abs_pos.mpr hv.ne
  have huU : |u| ≤ U := by rw [abs_of_neg hu.2]; linarith [hu.1]
  have hu1 : |u| ≤ 1 := huU.trans ((min_le_left _ _).trans (by norm_num))
  have hlogu : Real.log |u| ≤ 0 := Real.log_nonpos hu0.le hu1
  have hcut : (1 - q) * Real.log |u| ≤ -(T + 3 * Real.log 2) := by
    have h := Real.log_le_log hu0 (huU.trans (min_le_right _ _))
    rw [Real.log_exp] at h
    simpa only [mul_comm] using (le_div_iff₀ hd).mp h
  let qe := ((1 - ε) * c) ^ 2
  have hqe0 : 0 < qe := by
    dsimp [qe]
    rw [mul_pow]
    exact mul_pos (sq_pos_of_pos (by linarith [hε.2])) hq0
  have hqe : qe ≤ q := by
    have hh : (1 - ε) ^ 2 ≤ 1 := by nlinarith [hε.1, hε.2]
    dsimp [qe, q]
    rw [mul_pow]
    simpa using mul_le_mul_of_nonneg_right hh (sq_nonneg c)
  have hqe2 : 0 < qe + 2 := by positivity
  have hK := Riid288.curveK_pos ((1 - ε) * c) hΛ
  have hlogK : -Real.log (Riid288.curveK ((1 - ε) * c) Λ) ≤ T :=
    (neg_le_abs _).trans (o2C2w_curveLogBound n hn c Λ ε hΛ hc hε.1.le hε.2)
  have hlogv : Real.log |v| ≤ ((q + 2) / q) * Real.log |u| := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hv0 q) hYX
    rw [Real.log_rpow hv0, Real.log_rpow hu0] at h
    apply (mul_le_mul_iff_right₀ hq0).mp
    calc
      _ = q * Real.log |v| := by ring
      _ ≤ (q + 2) * Real.log |u| := h
      _ = _ := by field_simp <;> ring
  let s := (q + 2) / q - (qe + 2)
  have hs : 1 - q ≤ s := by
    dsimp [s]
    apply (mul_le_mul_iff_right₀ hq0).mp
    have hm := mul_le_mul_of_nonneg_left hqe hq0.le
    have heq : q * ((q + 2) / q) = q + 2 := by field_simp
    simp only [mul_sub, heq]
    nlinarith [mul_pos hd (by linarith : 0 < q + 2)]
  have hdiff : Real.log |v| - (qe + 2) * Real.log |u| ≤
      (1 - q) * Real.log |u| := by
    calc
      _ ≤ s * Real.log |u| := by dsimp [s]; nlinarith only [hlogv]
      _ ≤ _ := mul_le_mul_of_nonpos_right hs hlogu
  have hlog2 : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
  have ht : (qe + 2) * Real.log 2 ≤ 3 * Real.log 2 :=
    mul_le_mul_of_nonneg_right (by linarith [hqe, hq1]) hlog2
  have hnum : -Real.log (Riid288.curveK ((1 - ε) * c) Λ) + Real.log |v| ≤
      (qe + 2) * (Real.log |u| - Real.log 2) := by
    nlinarith only [hlogK, hdiff, ht, hcut]
  have hCpos : 0 < |uCurve ((1 - ε) * c) Λ v| := by
    rw [Riid288.uCurve_eq hqe0 hΛ, abs_neg, abs_of_pos (by positivity)]
    positivity
  refine ⟨hCpos, ?_⟩
  apply (Real.log_le_log_iff hCpos (by positivity : 0 < |u| / 2)).mp
  rw [Real.log_div hu0.ne' (by norm_num : (2 : ℝ) ≠ 0)]
  have hlogC : Real.log |uCurve ((1 - ε) * c) Λ v| =
      (-Real.log (Riid288.curveK ((1 - ε) * c) Λ) + Real.log |v|) / (qe + 2) := by
    rw [Riid288.uCurve_eq hqe0 hΛ, abs_neg, abs_of_pos (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_rpow hK, Real.log_rpow hv0]
    dsimp [qe]
    ring
  rw [hlogC]
  exact (div_le_iff₀ hqe2).mpr (by nlinarith only [hnum])

end CriticalCollapse.O2Chain
