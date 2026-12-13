module

public import CriticalCollapse.Proofs.O2Chain.ChartConversion
public import CriticalCollapse.Proofs.O2Chain.Background

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set

/-- Graph node O2-C2w (RR-O2 §0; RR64D-CLOSE §2.2): the logarithm
of the actual matching-curve coefficient is uniformly bounded for
`0 ≤ epsilon ≤ 1/2`. Its bound depends only on Lambda. -/
theorem o2C2w_curveLogBound
    (n : ℕ) (hn : 4 ≤ n) (c Λ ε : ℝ) (hΛ : Λ < 0)
    (hc : c ^ 2 = 1 - 1 / (2 * (n : ℝ))) (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) :
    |Real.log (Riid288.curveK ((1 - ε) * c) Λ)| ≤
      5 * (Real.log 4 + |Real.log (|Λ|)|) := by
  have hq := o2J2_positiveGap n hn c hc
  have hfactor : (1 / 4 : ℝ) ≤ (1 - ε) ^ 2 := by nlinarith
  have hce : (7 / 32 : ℝ) ≤ ((1 - ε) * c) ^ 2 := by
    calc
      7 / 32 = (1 / 4 : ℝ) * (7 / 8) := by norm_num
      _ ≤ (1 - ε) ^ 2 * c ^ 2 :=
        mul_le_mul hfactor hq.1 (by norm_num) (sq_nonneg _)
      _ = _ := by ring
  have hce0 : 0 < ((1 - ε) * c) ^ 2 := by linarith
  have hi : 1 / (((1 - ε) * c) ^ 2) ≤ 5 := by
    apply (div_le_iff₀ hce0).mpr
    linarith
  have hi2 : 1 / (2 * (((1 - ε) * c) ^ 2)) ≤ 3 := by
    apply (div_le_iff₀ (mul_pos (by norm_num) hce0)).mpr
    linarith
  have hz : |zC ((1 - ε) * c)| ≤ 5 := by
    unfold zC
    have hneg : -2 - 1 / (2 * (((1 - ε) * c) ^ 2)) < 0 := by
      have hi0 : 0 < 1 / (2 * (((1 - ε) * c) ^ 2)) := by positivity
      linarith only [hi0]
    rw [abs_of_neg hneg]
    linarith
  have hΛ0 : 0 < |Λ| := abs_pos.mpr hΛ.ne
  have h4 : (0 : ℝ) < 4 := by norm_num
  have hlog : Real.log (Riid288.curveK ((1 - ε) * c) Λ) =
      zC ((1 - ε) * c) * Real.log 4 +
        (1 / (((1 - ε) * c) ^ 2)) * Real.log |Λ| := by
    unfold Riid288.curveK
    rw [Real.log_mul (Real.rpow_pos_of_pos h4 _).ne'
      (Real.rpow_pos_of_pos hΛ0 _).ne', Real.log_rpow h4, Real.log_rpow hΛ0]
  rw [hlog]
  calc
    _ ≤ |zC ((1 - ε) * c) * Real.log 4| +
        |(1 / (((1 - ε) * c) ^ 2)) * Real.log (|Λ|)| := abs_add_le _ _
    _ = |zC ((1 - ε) * c)| * Real.log 4 +
        (1 / (((1 - ε) * c) ^ 2)) * |Real.log (|Λ|)| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)),
        abs_of_pos (one_div_pos.mpr hce0)]
    _ ≤ 5 * Real.log 4 + 5 * |Real.log (|Λ|)| := by
      gcongr
    _ = _ := by ring

/-- Graph node O2-C2w (RR-O2 §0, §7.1; RR64D-CLOSE §2.2): the
explicit source cutoff gives an epsilon-uniform logarithmic cap throughout
the first strip. This includes its terminal and matching-curve boundaries. -/
theorem o2C2w_stripLogCap
    (n : ℕ) (hn : 4 ≤ n) (c Λ ε v : ℝ) (hΛ : Λ < 0)
    (hc : c ^ 2 = 1 - 1 / (2 * (n : ℝ))) (hε : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hv : v < 0) (hvε : v ≤ vCurve ((1 - ε) * c) Λ (Elem.uEps ε)) :
    ε * (1 + Real.log (1 / |v|)) ≤
      1 + 5 * (Real.log 4 + |Real.log (|Λ|)|) + 3 * Real.log 2 := by
  have hq := o2J2_positiveGap n hn c hc
  have hc0 : 0 < c ^ 2 := by linarith [hq.1]
  have hce0 : 0 < ((1 - ε) * c) ^ 2 := by
    rw [mul_pow]
    exact mul_pos (sq_pos_of_pos (by linarith)) hc0
  have hce1 : ((1 - ε) * c) ^ 2 ≤ 1 := by
    have hf : (1 - ε) ^ 2 ≤ 1 := by nlinarith
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_right hf hc0.le).trans (by simpa using hq.2.1.le)
  have hK := Riid288.curveK_pos ((1 - ε) * c) hΛ
  have hu := abs_pos.mpr (Elem.uEps_neg hε).ne
  have hcv : 0 < |vCurve ((1 - ε) * c) Λ (Elem.uEps ε)| := by
    rw [Riid288.vCurve_eq hce0, abs_neg, abs_of_pos (mul_pos hK (Real.rpow_pos_of_pos hu _))]
    exact mul_pos hK (Real.rpow_pos_of_pos hu _)
  have hv0 : 0 < |v| := abs_pos.mpr hv.ne
  have hcomp : |vCurve ((1 - ε) * c) Λ (Elem.uEps ε)| ≤ |v| := by
    have hneg : vCurve ((1 - ε) * c) Λ (Elem.uEps ε) < 0 := by
      rw [Riid288.vCurve_eq hce0]
      exact neg_neg_of_pos (mul_pos hK (Real.rpow_pos_of_pos hu _))
    rw [abs_of_neg hneg, abs_of_neg hv]
    linarith
  have hlogcomp := Real.log_le_log (one_div_pos.mpr hv0)
    (one_div_le_one_div_of_le hcv hcomp)
  have hlogu : ε * Real.log (1 / |Elem.uEps ε|) = Real.log 2 := by
    rw [Elem.abs_uEps, one_div, Real.log_inv, Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    field_simp
  have hlogcurve : Real.log (1 / |vCurve ((1 - ε) * c) Λ (Elem.uEps ε)|) =
      -Real.log (Riid288.curveK ((1 - ε) * c) Λ) +
        (((1 - ε) * c) ^ 2 + 2) * Real.log (1 / |Elem.uEps ε|) := by
    rw [Riid288.vCurve_eq hce0, abs_neg,
      abs_of_pos (mul_pos hK (Real.rpow_pos_of_pos hu _)), one_div, Real.log_inv,
      Real.log_mul hK.ne' (Real.rpow_pos_of_pos hu _).ne', Real.log_rpow hu,
      one_div, Real.log_inv]
    ring
  have hB : 0 ≤ 5 * (Real.log 4 + |Real.log (|Λ|)|) := by
    have : 0 ≤ Real.log (4 : ℝ) := Real.log_nonneg (by norm_num)
    positivity
  have hlogK := (neg_le_abs (Real.log (Riid288.curveK ((1 - ε) * c) Λ))).trans
    (o2C2w_curveLogBound n hn c Λ ε hΛ hc hε.le hε1)
  calc
    _ ≤ ε * (1 + Real.log (1 / |vCurve ((1 - ε) * c) Λ (Elem.uEps ε)|)) := by gcongr
    _ = ε + ε * (-Real.log (Riid288.curveK ((1 - ε) * c) Λ)) +
        (((1 - ε) * c) ^ 2 + 2) * Real.log 2 := by rw [hlogcurve, ← hlogu]; ring
    _ ≤ 1 + 5 * (Real.log 4 + |Real.log (|Λ|)|) + 3 * Real.log 2 := by
      have hm := mul_le_mul_of_nonneg_left hlogK hε.le
      have hBmul : ε * (5 * (Real.log 4 + |Real.log (|Λ|)|)) ≤
          5 * (Real.log 4 + |Real.log (|Λ|)|) := by
        nlinarith only [hε1, hB]
      have hterm := mul_le_mul_of_nonneg_right
        (by linarith : ((1 - ε) * c) ^ 2 + 2 ≤ 3)
        (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
      linarith only [hm, hBmul, hterm, hε1]

/-- Graph node O2-C2w (RR-O2 §0, lines 11--14): the first strip in
the original negative double-null chart, including both null boundaries. -/
noncomputable def firstStrip (c Λ uIn ε : ℝ) : Set (ℝ × ℝ) :=
  {p | uIn ≤ p.1 ∧ p.1 < 0 ∧ vCurve ((1 - ε) * c) Λ p.1 ≤ p.2 ∧
    p.2 ≤ vCurve ((1 - ε) * c) Λ (Elem.uEps ε)}

/-- Graph node O2-C2w (RR-O2 §0, F-a; RR64D-CLOSE §2.2): an
explicit positive cone cutoff, fixed before epsilon, puts every point of
the actual strip in the geometry required for weak-estimate conversion. -/
theorem o2C2w_stripGeometry
    (n : ℕ) (hn : 4 ≤ n) (c Λ : ℝ) (hΛ : Λ < 0)
    (hc : c ^ 2 = 1 - 1 / (2 * (n : ℝ))) :
    ∃ U > 0, ∀ uIn ∈ Ico (-U) 0, ∀ ε ∈ Ioc 0 (1 / 2 : ℝ),
      ∀ p ∈ firstStrip c Λ uIn ε,
        p.1 ∈ Icc uIn (Elem.uEps ε) ∧ p.2 < 0 ∧ |p.2| ≤ |p.1| ∧ |p.1| ≤ 1 := by
  let T := 5 * (Real.log 4 + |Real.log (|Λ|)|)
  let U := min (1 / 2) (Real.exp (-T))
  refine ⟨U, lt_min (by norm_num) (Real.exp_pos _), ?_⟩
  intro uIn huIn ε hε p hp
  obtain ⟨hpu, hu, hvlo, hvhi⟩ := hp
  have hq := o2J2_positiveGap n hn c hc
  have hc0 : 0 < c ^ 2 := by linarith [hq.1]
  have hce : 0 < ((1 - ε) * c) ^ 2 := by
    rw [mul_pow]
    exact mul_pos (sq_pos_of_pos (by linarith [hε.2])) hc0
  have hK := Riid288.curveK_pos ((1 - ε) * c) hΛ
  have hu0 : 0 < |p.1| := abs_pos.mpr hu.ne
  have hue0 : 0 < |Elem.uEps ε| := abs_pos.mpr (Elem.uEps_neg hε.1).ne
  have hcv : vCurve ((1 - ε) * c) Λ (Elem.uEps ε) < 0 := by
    rw [Riid288.vCurve_eq hce]
    exact neg_neg_of_pos (mul_pos hK (Real.rpow_pos_of_pos hue0 _))
  have hv : p.2 < 0 := hvhi.trans_lt hcv
  have hule : p.1 ≤ Elem.uEps ε := by
    have hpow : |Elem.uEps ε| ^ (((1 - ε) * c) ^ 2 + 2) ≤
        |p.1| ^ (((1 - ε) * c) ^ 2 + 2) := by
      rw [Riid288.vCurve_eq hce] at hvlo hvhi
      exact (mul_le_mul_iff_right₀ hK).mp (by linarith only [hvlo, hvhi])
    have h := (Real.rpow_le_rpow_iff hue0.le hu0.le (by positivity)).mp hpow
    rw [abs_of_neg (Elem.uEps_neg hε.1), abs_of_neg hu] at h
    linarith only [h]
  have huU : |p.1| ≤ U := by
    rw [abs_of_neg hu]
    linarith [huIn.1]
  have hu1 : |p.1| ≤ 1 := huU.trans ((min_le_left _ _).trans (by norm_num))
  have hKbound : Riid288.curveK ((1 - ε) * c) Λ ≤ Real.exp T := by
    rw [← Real.exp_log hK]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans
      (o2C2w_curveLogBound n hn c Λ ε hΛ hc hε.1.le hε.2))
  have hmul : Real.exp T * |p.1| ≤ 1 := by
    calc
      _ ≤ Real.exp T * Real.exp (-T) :=
        mul_le_mul_of_nonneg_left (huU.trans (min_le_right _ _)) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hvu : |p.2| ≤ |p.1| := by
    have hpow := Real.rpow_le_rpow_of_exponent_ge hu0 hu1
      (by linarith only [hce] : (2 : ℝ) ≤ ((1 - ε) * c) ^ 2 + 2)
    rw [Real.rpow_two] at hpow
    have hcurveBound : |vCurve ((1 - ε) * c) Λ p.1| ≤ |p.1| := by
      rw [Riid288.vCurve_eq hce, abs_neg,
        abs_of_pos (mul_pos hK (Real.rpow_pos_of_pos hu0 _))]
      calc
        _ ≤ Real.exp T * |p.1| ^ (2 : ℕ) :=
          mul_le_mul hKbound hpow (Real.rpow_nonneg hu0.le _) (Real.exp_pos _).le
        _ ≤ |p.1| := by nlinarith only [mul_le_mul_of_nonneg_right hmul hu0.le]
    have hcv' : vCurve ((1 - ε) * c) Λ p.1 < 0 := by
      rw [Riid288.vCurve_eq hce]
      exact neg_neg_of_pos (mul_pos hK (Real.rpow_pos_of_pos hu0 _))
    rw [abs_of_neg hcv'] at hcurveBound
    rw [abs_of_neg hv]
    linarith only [hvlo, hcurveBound]
  exact ⟨⟨hpu, hule⟩, hv, hvu, hu1⟩

end CriticalCollapse.O2Chain
