module

public import CriticalCollapse.Proofs.O2Chain.RadiusMoments
public import CriticalCollapse.Proofs.O2Chain.LogBounds
public import CriticalCollapse.Proofs.O2Chain.ChartConversion

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set MeasureTheory DoubleNull

/-- Graph node O2-MJ (RR-O2 §4.0, K2): the matched-chart B4 logarithm
controls the original v-derivative logarithm, with the exact chart correction.
Both derivative domains remain fixed and may be different. -/
theorem o2Mj_radiusLog_from_charts
    {D De : Set (ℝ × ℝ)} {r re : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (n : ℕ) (hn : 4 ≤ n) (c ε A : ℝ)
    (hc : c ^ 2 = 1 - 1 / (2 * (n : ℝ))) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hA : 0 ≤ A) (hu : p.1 < 0) (hv : p.2 < 0)
    (hu1 : |p.1| ≤ 1) (hvu : |p.2| ≤ |p.1|)
    (hr : 0 < partialV D r p) (hre : 0 < partialV De re p)
    (hm : |Real.log (chartVPartial (1 / (2 * (1 - ((1 - ε) * c) ^ 2)))
        (((1 - ε) * c) ^ 2) De re p) - Real.log (chartVPartial n (c ^ 2) D r p)| ≤
          A * ε * (1 + Real.log (1 / |p.1|))) :
    |Real.log (partialV De re p) - Real.log (partialV D r p)| ≤
      (A + 4 * (n : ℝ) + 2) * ε * (1 + Real.log (1 / |p.2|)) := by
  let ne := 1 / (2 * (1 - ((1 - ε) * c) ^ 2))
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 4) hn)
  have hratio := o2C2w_logChartRatio n hn c ε hc hε hε1
  have hne : 0 < ne := hratio.1
  have hx : 0 < |p.1| := abs_pos.mpr hu.ne
  have hy : 0 < |p.2| := abs_pos.mpr hv.ne
  have hell0 : 0 ≤ Real.log (1 / |p.1|) :=
    Real.log_nonneg ((le_div_iff₀ hx).mpr (by simpa using hu1))
  have hell : Real.log (1 / |p.1|) ≤ Real.log (1 / |p.2|) :=
    Real.log_le_log (one_div_pos.mpr hx) (one_div_le_one_div_of_le hy hvu)
  have hq := o2J2_positiveGap n hn c hc
  have hL : 0 ≤ ε * (2 - ε) * c ^ 2 * Real.log (1 / |p.2|) :=
    mul_nonneg (mul_nonneg (mul_nonneg hε (by linarith)) (sq_nonneg c)) (hell0.trans hell)
  have hLb : ε * (2 - ε) * c ^ 2 * Real.log (1 / |p.2|) ≤
      2 * ε * (1 + Real.log (1 / |p.2|)) := by
    have he : ε * (2 - ε) * c ^ 2 ≤ 2 * ε := by
      have hh := mul_le_mul_of_nonneg_left hq.2.1.le
        (show 0 ≤ ε * (2 - ε) by nlinarith)
      nlinarith [sq_nonneg ε]
    have hh := mul_le_mul_of_nonneg_right he (hell0.trans hell)
    nlinarith only [hh, hε]
  have hlog (m q d : ℝ) (hm : 0 < m) (hd : 0 < d) :
      Real.log (2 * m * |p.2| ^ q * d) =
        Real.log 2 + Real.log m + q * Real.log |p.2| + Real.log d := by
    rw [Real.log_mul (by positivity : 2 * m * |p.2| ^ q ≠ 0) hd.ne',
      Real.log_mul (by positivity : 2 * m ≠ 0) (Real.rpow_pos_of_pos hy q).ne',
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hm.ne', Real.log_rpow hy]
  have hId : Real.log (partialV De re p) - Real.log (partialV D r p) =
      (Real.log (chartVPartial ne (((1 - ε) * c) ^ 2) De re p) -
        Real.log (chartVPartial n (c ^ 2) D r p)) - Real.log (ne / n) -
          ε * (2 - ε) * c ^ 2 * Real.log (1 / |p.2|) := by
    unfold chartVPartial
    rw [hlog ne _ _ hne hre, hlog n _ _ hn0 hr,
      Real.log_div hne.ne' hn0.ne', one_div, Real.log_inv]
    ring
  rw [hId]
  have htri (x y z : ℝ) : |x - y - z| ≤ |x| + |y| + |z| :=
    (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
  have hh := htri (Real.log (chartVPartial ne (((1 - ε) * c) ^ 2) De re p) -
    Real.log (chartVPartial n (c ^ 2) D r p)) (Real.log (ne / n))
      (ε * (2 - ε) * c ^ 2 * Real.log (1 / |p.2|))
  rw [abs_of_nonneg hL] at hh
  have hAell := mul_le_mul_of_nonneg_left hell (mul_nonneg hA hε)
  have hnell := mul_le_mul_of_nonneg_left (show 1 ≤ 1 + Real.log (1 / |p.2|) by linarith)
    (show 0 ≤ 4 * (n : ℝ) * ε by positivity)
  have hnr : |Real.log (ne / n)| ≤ 4 * (n : ℝ) * ε := hratio.2
  nlinarith only [hh, hm, hnr, hLb, hAell, hnell]

/-- Graph node O2-MJ (RR-O2 §4.0, K3): integrate the actual radius
perturbation from the matching curve. Logarithmic derivative control and
the C0 radius profile give the full error, with no integrated radius-error
premise. The two fields retain their separate fixed derivative domains. -/
theorem o2Mj_radiusPerturbation_integral
    {D De : Set (ℝ × ℝ)} {r re : ℝ × ℝ → ℝ} {u b v q A B H X ε : ℝ}
    (hD : UniqueDiffOn ℝ D) (hDe : UniqueDiffOn ℝ De)
    (hr : ContDiffOn ℝ 2 r D) (hre : ContDiffOn ℝ 2 re De)
    (hbv : b ≤ v) (hv : v < 0) (hb1 : |b| ≤ 1)
    (hq : 0 ≤ q) (hq1 : q < 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hH : 0 ≤ H) (hX : 0 ≤ X) (hε : 0 ≤ ε)
    (hseg : ∀ t ∈ Icc b v, (u, t) ∈ D)
    (hsege : ∀ t ∈ Icc b v, (u, t) ∈ De)
    (hpoint : ∀ t ∈ Icc b v,
      0 < partialV D r (u, t) ∧ 0 < partialV De re (u, t) ∧
      partialV D r (u, t) ≤ B * (1 + X * |t| ^ (-q)) ∧
      ε * (1 + Real.log (1 / |t|)) ≤ H ∧
      |Real.log (partialV De re (u, t)) - Real.log (partialV D r (u, t))| ≤
        A * ε * (1 + Real.log (1 / |t|))) :
    |re (u, v) - r (u, v)| ≤ |re (u, b) - r (u, b)| +
      Real.exp (A * H) * A * B * ε *
        (|b| * (2 + Real.log (1 / |b|)) + 2 * X / (1 - q) ^ 2) := by
  have hb : b < 0 := hbv.trans_lt hv
  let ell := fun t : ℝ => 1 + Real.log (1 / |t|)
  let K := Real.exp (A * H) * A * B
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hcont : ContinuousOn (fun t => partialV D r (u, t)) (Icc b v) :=
    (contDiffOn_partialV (n := 1) hr hD).continuousOn.comp (by fun_prop) hseg
  have hconte : ContinuousOn (fun t => partialV De re (u, t)) (Icc b v) :=
    (contDiffOn_partialV (n := 1) hre hDe).continuousOn.comp (by fun_prop) hsege
  have hell : ContinuousOn ell (Icc b v) :=
    continuousOn_const.add ((continuousOn_const.div continuousOn_id.abs
      (fun t ht => abs_ne_zero.mpr (ht.2.trans_lt hv).ne)).log
        (fun t ht => (one_div_pos.mpr (abs_pos.mpr (ht.2.trans_lt hv).ne)).ne'))
  have hpow : ContinuousOn (fun t : ℝ => |t| ^ (-q)) (Icc b v) :=
    continuousOn_id.abs.rpow_const (fun t ht => Or.inl (abs_ne_zero.mpr (ht.2.trans_lt hv).ne))
  have hell0 (t : ℝ) (ht : t ∈ Icc b v) : 0 ≤ ell t := by
    have ht0 : 0 < |t| := abs_pos.mpr (ht.2.trans_lt hv).ne
    have ht1 : |t| ≤ 1 := by rw [abs_of_neg (ht.2.trans_lt hv), abs_of_neg hb] at *; linarith [ht.1]
    have hh := Real.log_nonneg ((le_div_iff₀ ht0).mpr (by simpa using ht1))
    dsimp [ell]; linarith only [hh]
  have hi := hcont.intervalIntegrable_of_Icc (μ := volume) hbv
  have hie := hconte.intervalIntegrable_of_Icc (μ := volume) hbv
  have hiell := hell.intervalIntegrable_of_Icc (μ := volume) hbv
  have hipowell : IntervalIntegrable (fun t => |t| ^ (-q) * ell t) volume b v :=
    (hpow.mul hell).intervalIntegrable_of_Icc hbv
  have hbound (t : ℝ) (ht : t ∈ Icc b v) :
      |partialV De re (u, t) - partialV D r (u, t)| ≤
        K * ε * (ell t + X * (|t| ^ (-q) * ell t)) := by
    obtain ⟨hd, hde, hprofile, hcap, hlog⟩ := hpoint t ht
    have hcap' : |Real.log (partialV De re (u, t)) - Real.log (partialV D r (u, t))| ≤ A * H :=
      hlog.trans (by nlinarith only [mul_le_mul_of_nonneg_left hcap hA])
    have hraw := o2C2w_radiusDifference _ _ (A * H) hd hde (mul_nonneg hA hH) hcap'
    calc
      _ ≤ Real.exp (A * H) * partialV D r (u, t) *
          |Real.log (partialV De re (u, t)) - Real.log (partialV D r (u, t))| := hraw
      _ ≤ Real.exp (A * H) * (B * (1 + X * |t| ^ (-q))) * (A * ε * ell t) := by
        gcongr
      _ = _ := by dsimp [K]; ring
  have hInt : (∫ t in b..v, |partialV De re (u, t) - partialV D r (u, t)|) ≤
      K * ε * (|b| * (2 + Real.log (1 / |b|)) + 2 * X / (1 - q) ^ 2) := by
    have himajor : IntervalIntegrable
        (fun t => K * ε * (ell t + X * (|t| ^ (-q) * ell t))) volume b v :=
      (hiell.add (hipowell.const_mul X)).const_mul (K * ε)
    have hm0 := o2Mj_negativeLogMoment hbv hv hb1 (by norm_num : (0 : ℝ) < 1)
    simp only [sub_self, Real.rpow_zero, one_mul, Real.rpow_one, div_one] at hm0
    have hmq := o2Mj_negativeLogUniform hbv hv hb1 (by linarith : 0 < 1 - q)
      (by linarith : 1 - q ≤ 1)
    simp only [show (1 - q) - 1 = -q by ring] at hmq
    calc
      _ ≤ ∫ t in b..v, K * ε * (ell t + X * (|t| ^ (-q) * ell t)) :=
        intervalIntegral.integral_mono_on hbv (hie.sub hi).abs himajor hbound
      _ = K * ε * ((∫ t in b..v, ell t) + X * ∫ t in b..v, |t| ^ (-q) * ell t) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hiell
          (hipowell.const_mul X), intervalIntegral.integral_const_mul]
      _ ≤ K * ε * (|b| * (2 + Real.log (1 / |b|)) + X * (2 / (1 - q) ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hK hε)
        apply add_le_add
        · convert hm0 using 1 <;> ring
        · exact mul_le_mul_of_nonneg_left hmq hX
      _ = _ := by ring
  have hFTC := Energy2.integral_partialV_segment hD (hr.of_le (by norm_num))
    (a := b) (b := v) (u := u) (by simpa only [uIcc_of_le hbv] using hseg)
  have hFTCe := Energy2.integral_partialV_segment hDe (hre.of_le (by norm_num))
    (a := b) (b := v) (u := u) (by simpa only [uIcc_of_le hbv] using hsege)
  have hId : re (u, v) - r (u, v) = (re (u, b) - r (u, b)) +
      ∫ t in b..v, partialV De re (u, t) - partialV D r (u, t) := by
    rw [intervalIntegral.integral_sub hie hi, hFTC, hFTCe]
    ring
  rw [hId]
  exact (abs_add_le _ _).trans (add_le_add le_rfl
    ((intervalIntegral.abs_integral_le_integral_abs hbv).trans hInt))

end CriticalCollapse.O2Chain
