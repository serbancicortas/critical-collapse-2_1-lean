module

public import CriticalCollapse.Proofs.O2Chain.RadiusCurve

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set

/-- Graph node O2-RI-L1 (RR-O2 §3.4; RR-P4): the true perturbed
matching curve is uniformly comparable to the unperturbed power c²+2.
Both comparison constants precede epsilon and u; the exact terminal
cutoff controls the changing exponent without an epsilon-dependent constant. -/
theorem o2RiL1_matchingComparability
    (n : ℕ) (hn : 4 ≤ n) (c Λ : ℝ) (hΛ : Λ < 0)
    (hc : c ^ 2 = 1 - 1 / (2 * (n : ℝ))) :
    ∃ lo > 0, ∃ hi > 0, ∀ ε ∈ Ioc 0 (1 / 2 : ℝ), ∀ u : ℝ,
      u < 0 → u ≤ Elem.uEps ε → |u| ≤ 1 →
      lo * |u| ^ (c ^ 2 + 2) ≤ |vCurve ((1 - ε) * c) Λ u| ∧
      |vCurve ((1 - ε) * c) Λ u| ≤ hi * |u| ^ (c ^ 2 + 2) := by
  obtain ⟨hi, hhi, hwidth⟩ := o2Mj_matchingRadiusMoments n hn c Λ hΛ hc
  let T := 5 * (Real.log 4 + |Real.log (|Λ|)|)
  refine ⟨Real.exp (-T), Real.exp_pos _, hi, hhi, ?_⟩
  intro ε hε u hu huε hu1
  have hq := o2J2_positiveGap n hn c hc
  have hqe : 0 < ((1 - ε) * c) ^ 2 := by
    rw [mul_pow]
    exact mul_pos (sq_pos_of_pos (by linarith [hε.2])) (by linarith [hq.1])
  have hqq : ((1 - ε) * c) ^ 2 ≤ c ^ 2 := by
    rw [mul_pow]
    have hh : (1 - ε) ^ 2 ≤ 1 := by nlinarith [hε.1, hε.2]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hh (sq_nonneg c)
  have hx : 0 < |u| := abs_pos.mpr hu.ne
  have hK := Riid288.curveK_pos ((1 - ε) * c) hΛ
  have hlog := o2C2w_curveLogBound n hn c Λ ε hΛ hc hε.1.le hε.2
  have hlo : Real.exp (-T) ≤ Riid288.curveK ((1 - ε) * c) Λ := by
    rw [← Real.exp_log hK]
    apply Real.exp_le_exp.mpr
    have hh := (neg_le_abs (Real.log (Riid288.curveK ((1 - ε) * c) Λ))).trans hlog
    dsimp [T]
    linarith only [hh]
  refine ⟨?_, (hwidth ε hε u hu huε hu1).1⟩
  rw [Riid288.vCurve_eq hqe, abs_neg, abs_of_pos (mul_pos hK (Real.rpow_pos_of_pos hx _))]
  exact mul_le_mul hlo (Real.rpow_le_rpow_of_exponent_ge hx hu1 (by linarith))
    (Real.rpow_nonneg hx.le _) hK.le

/-- Graph node O2-RI-L1 (RR-O2 §3.4): the prescribed eta range
makes the integrated Region I radius kernel strictly integrable, without
shrinking eta after the background cone is chosen. -/
theorem o2RiL1_radiusKernelMargin
    (n : ℕ) (hn : 4 ≤ n) (c η : ℝ)
    (hc : c ^ 2 = 1 - 1 / (2 * (n : ℝ)))
    (hη : η ∈ Ioc 0 ((2 - c ^ 2 * (c ^ 2 + 1)) / 40)) :
    c ^ 2 + 4 * (η / (40 * (n : ℝ))) < 1 := by
  have hq := o2J2_positiveGap n hn c hc
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 4) hn)
  have hden : 0 < 40 * (n : ℝ) := by positivity
  have hηsmall : η < 5 := by
    have hh : 0 ≤ c ^ 2 * (c ^ 2 + 1) := by positivity
    linarith [hη.2]
  rw [hc]
  have h1 : 4 * (η / (40 * (n : ℝ))) < 1 / (2 * (n : ℝ)) := by
    apply (lt_div_iff₀ (show 0 < 2 * (n : ℝ) by positivity)).mpr
    have he : 4 * (η / (40 * (n : ℝ))) * (2 * (n : ℝ)) = η / 5 := by
      field_simp
      ring
    rw [he]
    linarith
  linarith only [h1]

end CriticalCollapse.O2Chain
