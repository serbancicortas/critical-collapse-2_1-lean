module

public import CriticalCollapse.Proofs.O2Chain.StripGeometry

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set

/-- Graph node O2-MJ (RR-O2 §4.0, K3--K4): the actual perturbed
matching-curve width and its logarithmic moment have the background
power c^2+2, uniformly in epsilon. The terminal cutoff u<=u_epsilon
controls the exponent change exactly through |u_epsilon|^(-2 epsilon)=4. -/
theorem o2Mj_matchingRadiusMoments
    (n : ℕ) (hn : 4 ≤ n) (c Λ : ℝ) (hΛ : Λ < 0)
    (hc : c ^ 2 = 1 - 1 / (2 * (n : ℝ))) :
    ∃ C > 0, ∀ ε ∈ Ioc 0 (1 / 2 : ℝ), ∀ u : ℝ,
      u < 0 → u ≤ Elem.uEps ε → |u| ≤ 1 →
      |vCurve ((1 - ε) * c) Λ u| ≤ C * |u| ^ (c ^ 2 + 2) ∧
      |vCurve ((1 - ε) * c) Λ u| * (2 + Real.log (1 / |vCurve ((1 - ε) * c) Λ u|)) ≤
        C * |u| ^ (c ^ 2 + 2) * (1 + Real.log (1 / |u|)) := by
  let T := 5 * (Real.log 4 + |Real.log (|Λ|)|)
  have hT : 0 ≤ T := by
    have : 0 ≤ Real.log (4 : ℝ) := Real.log_nonneg (by norm_num)
    dsimp [T]; positivity
  let Cw := 4 * Real.exp T
  let C := Cw * (T + 5)
  have hCw : 0 < Cw := by dsimp [Cw]; positivity
  have hC : 0 < C := mul_pos hCw (by linarith)
  refine ⟨C, hC, ?_⟩
  intro ε hε u hu huε hu1
  have hq := o2J2_positiveGap n hn c hc
  have hqe : 0 < ((1 - ε) * c) ^ 2 := by
    rw [mul_pow]
    exact mul_pos (sq_pos_of_pos (by linarith [hε.2])) (by linarith [hq.1])
  have hqe1 : ((1 - ε) * c) ^ 2 ≤ 1 := by
    rw [mul_pow]
    have hfactor : (1 - ε) ^ 2 ≤ 1 := by nlinarith [hε.1, hε.2]
    exact (mul_le_mul_of_nonneg_right hfactor (sq_nonneg c)).trans (by simpa using hq.2.1.le)
  have hx : 0 < |u| := abs_pos.mpr hu.ne
  have hxε : 0 < |Elem.uEps ε| := abs_pos.mpr (Elem.uEps_neg hε.1).ne
  have hux : |Elem.uEps ε| ≤ |u| := by
    rw [abs_of_neg (Elem.uEps_neg hε.1), abs_of_neg hu]
    linarith only [huε]
  have hchange : |u| ^ (((1 - ε) * c) ^ 2 - c ^ 2) ≤ 4 := by
    have hexp : -2 * ε ≤ ((1 - ε) * c) ^ 2 - c ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hq.2.1.le
        (show 0 ≤ ε * (2 - ε) by nlinarith [hε.1, hε.2])
      nlinarith [sq_nonneg ε]
    calc
      _ ≤ |u| ^ (-2 * ε) := Real.rpow_le_rpow_of_exponent_ge hx hu1 hexp
      _ ≤ |Elem.uEps ε| ^ (-2 * ε) :=
        Real.rpow_le_rpow_of_nonpos hxε hux (by nlinarith [hε.1])
      _ = 4 := Elem.bn01_abs_rpow_neg_two_eps hε.1
  have hK := Riid288.curveK_pos ((1 - ε) * c) hΛ
  have hKlog := o2C2w_curveLogBound n hn c Λ ε hΛ hc hε.1.le hε.2
  have hKb : Riid288.curveK ((1 - ε) * c) Λ ≤ Real.exp T := by
    rw [← Real.exp_log hK]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans hKlog)
  have hwidth : |vCurve ((1 - ε) * c) Λ u| ≤ Cw * |u| ^ (c ^ 2 + 2) := by
    rw [Riid288.vCurve_eq hqe, abs_neg, abs_of_pos (mul_pos hK (Real.rpow_pos_of_pos hx _))]
    have hpow : |u| ^ (((1 - ε) * c) ^ 2 + 2) =
        |u| ^ (c ^ 2 + 2) * |u| ^ (((1 - ε) * c) ^ 2 - c ^ 2) := by
      rw [← Real.rpow_add hx]
      congr 1
      ring
    rw [hpow]
    calc
      _ ≤ Real.exp T * (|u| ^ (c ^ 2 + 2) * 4) := by gcongr
      _ = _ := by dsimp [Cw]; ring
  have hell0 : 0 ≤ Real.log (1 / |u|) :=
    Real.log_nonneg ((le_div_iff₀ hx).mpr (by simpa using hu1))
  have hlogcurve : Real.log (1 / |vCurve ((1 - ε) * c) Λ u|) =
      -Real.log (Riid288.curveK ((1 - ε) * c) Λ) +
        (((1 - ε) * c) ^ 2 + 2) * Real.log (1 / |u|) := by
    rw [Riid288.vCurve_eq hqe, abs_neg,
      abs_of_pos (mul_pos hK (Real.rpow_pos_of_pos hx _)), one_div, Real.log_inv,
      Real.log_mul hK.ne' (Real.rpow_pos_of_pos hx _).ne', Real.log_rpow hx,
      one_div, Real.log_inv]
    ring
  have hlogb : 2 + Real.log (1 / |vCurve ((1 - ε) * c) Λ u|) ≤
      (T + 5) * (1 + Real.log (1 / |u|)) := by
    rw [hlogcurve]
    have hneg := (neg_le_abs _).trans hKlog
    have hterm := mul_le_mul_of_nonneg_right (show ((1 - ε) * c) ^ 2 + 2 ≤ 3 by linarith) hell0
    have hTextra := mul_nonneg hT hell0
    nlinarith only [hneg, hterm, hTextra, hT, hell0]
  constructor
  · exact hwidth.trans (mul_le_mul_of_nonneg_right
      (show Cw ≤ C by dsimp [C]; nlinarith only [hCw, hT]) (Real.rpow_nonneg (abs_nonneg _) _))
  · calc
      _ ≤ |vCurve ((1 - ε) * c) Λ u| * ((T + 5) * (1 + Real.log (1 / |u|))) :=
        mul_le_mul_of_nonneg_left hlogb (abs_nonneg _)
      _ ≤ (Cw * |u| ^ (c ^ 2 + 2)) * ((T + 5) * (1 + Real.log (1 / |u|))) := by gcongr
      _ = _ := by dsimp [C]; ring

end CriticalCollapse.O2Chain
