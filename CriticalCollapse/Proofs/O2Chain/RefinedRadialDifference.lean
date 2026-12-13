module

public import CriticalCollapse.Proofs.O2Chain.ChartConversion
public import CriticalCollapse.Proofs.O2Chain.BondiTransport

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set

/-- Graph node O2-D2 (RR-63D-64C1 section 3.4): the Bondi quotient
is unchanged by the positive coordinate multiplier, separately on each
solution's fixed derivative domain. -/
theorem o2D2_radialChartQuotient {D : Set (ℝ × ℝ)}
    {r f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {m q : ℝ}
    (hm : 0 < m) (hv : p.2 ≠ 0) :
    chartVPartial m q D f p / chartVPartial m q D r p = bondiRadial D r f p := by
  have hmul : 2 * m * |p.2| ^ q ≠ 0 := by
    exact (mul_pos (mul_pos (by norm_num) hm)
      (Real.rpow_pos_of_pos (abs_pos.mpr hv) q)).ne'
  simp only [chartVPartial, bondiRadial, mul_div_mul_left _ _ hmul]

/-- Graph node O2-D2 (RR-63D-64C1 section 3.4): the exact quotient
difference uses each solution's own outgoing coordinate. No common-chart
Jacobian error is introduced. -/
theorem o2D2_relativeRadialIdentity {d de f fe ε : ℝ}
    (hd : 0 < d) (hde : 0 < de) :
    fe / de - (1 - ε) * (f / d) =
      Real.exp (-(Real.log de - Real.log d)) * (fe - (1 - ε) * f) / d +
        (1 - ε) * (f / d) * (Real.exp (-(Real.log de - Real.log d)) - 1) := by
  have he : Real.exp (-(Real.log de - Real.log d)) = d / de := by
    rw [neg_sub, Real.exp_sub, Real.exp_log hd, Real.exp_log hde]
  rw [he]
  field_simp
  <;> ring

/-- Graph node O2-D2 (RR-63D-64C1 section 3.4(b)): the refined
relative Bondi identity on the actual two fields, using separate fixed
domains and the exact source coordinate multipliers. -/
theorem o2D2_actualRelativeRadialIdentity {D De : Set (ℝ × ℝ)}
    {r φ re φe : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {n ne q qe ε : ℝ}
    (hn : 0 < n) (hne : 0 < ne) (hv : p.2 ≠ 0)
    (hr : 0 < partialV D r p) (hre : 0 < partialV De re p) :
    let d := chartVPartial n q D r p
    let de := chartVPartial ne qe De re p
    let P := chartVPartial ne qe De φe p - (1 - ε) * chartVPartial n q D φ p
    let δ := Real.log de - Real.log d
    bondiRadial De re φe p - (1 - ε) * bondiRadial D r φ p =
      Real.exp (-δ) * P / d +
        (1 - ε) * bondiRadial D r φ p * (Real.exp (-δ) - 1) := by
  intro d de P δ
  have hd : 0 < d := by
    dsimp [d, chartVPartial]
    exact mul_pos (mul_pos (mul_pos (by norm_num) hn)
      (Real.rpow_pos_of_pos (abs_pos.mpr hv) _)) hr
  have hde : 0 < de := by
    dsimp [de, chartVPartial]
    exact mul_pos (mul_pos (mul_pos (by norm_num) hne)
      (Real.rpow_pos_of_pos (abs_pos.mpr hv) _)) hre
  have hh := o2D2_relativeRadialIdentity
    (f := chartVPartial n q D φ p) (fe := chartVPartial ne qe De φe p)
    (ε := ε) hd hde
  simpa only [d, de, P, δ, o2D2_radialChartQuotient hn hv,
    o2D2_radialChartQuotient hne hv] using hh

/-- Graph node O2-D2 (RR-63D-64C1 sections 3.4, 3.6): retain the
ordinary loss l on the ordinary scalar amplitude a, while allowing the
larger loss m on the second amplitude b. This is the numerical quotient
step, rather than a full predecessor contract. -/
theorem o2D2_relativeRadialBound {d de f fe ε a b l m H : ℝ}
    (hd : 0 < d) (hde : 0 < de) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 0 ≤ l) (hlm : l ≤ m)
    (hH : 0 ≤ H)
    (hf : |f / d| ≤ a + b)
    (hP : |(fe - (1 - ε) * f) / d| ≤ ε * (l * a + m * b))
    (hE : Real.exp (-(Real.log de - Real.log d)) ≤ H)
    (hδ : |Real.exp (-(Real.log de - Real.log d)) - 1| ≤ ε * l) :
    |fe / de - (1 - ε) * (f / d)| ≤ ε * (H + 1) * (l * a + m * b) := by
  have hscale : |1 - ε| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
  have hm : 0 ≤ m := hl.trans hlm
  have hmix : (a + b) * l ≤ l * a + m * b := by
    nlinarith [mul_le_mul_of_nonneg_right hlm hb]
  rw [o2D2_relativeRadialIdentity hd hde]
  calc
    _ ≤ |Real.exp (-(Real.log de - Real.log d)) * ((fe - (1 - ε) * f) / d)| +
        |(1 - ε) * (f / d) * (Real.exp (-(Real.log de - Real.log d)) - 1)| := by
      simpa only [mul_div_assoc] using abs_add_le
        (Real.exp (-(Real.log de - Real.log d)) * (fe - (1 - ε) * f) / d)
        ((1 - ε) * (f / d) * (Real.exp (-(Real.log de - Real.log d)) - 1))
    _ ≤ H * (ε * (l * a + m * b)) + 1 * (a + b) * (ε * l) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact add_le_add (mul_le_mul hE hP (abs_nonneg _) hH)
        (mul_le_mul (mul_le_mul hscale hf (abs_nonneg _) zero_le_one) hδ
          (abs_nonneg _) (by positivity))
    _ ≤ ε * (H + 1) * (l * a + m * b) := by
      nlinarith [mul_le_mul_of_nonneg_left hmix hε]

/-- Graph node O2-D2 (RR-63D-64C1 section 3.4): division by the
background radius profile preserves the two scalar losses and produces
the full minimum, with no indicator replacement. -/
theorem o2D2_refinedProfileQuotient {X Y a b l m : ℝ}
    (hX : 0 < X) (hY : 0 ≤ Y) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hl : 0 ≤ l) (hm : 0 ≤ m) :
    (l * a * X + m * b * Y) / (X + Y) ≤
      l * a + m * b * min 1 (Y / X) := by
  have hsum : 0 < X + Y := by positivity
  have hfirst : X / (X + Y) ≤ 1 := (div_le_one hsum).mpr (by linarith)
  have hsecond : Y / (X + Y) ≤ min 1 (Y / X) := by
    apply le_min
    · exact (div_le_one hsum).mpr (by linarith)
    · exact div_le_div_of_nonneg_left hY hX (by linarith)
  calc
    _ = l * a * (X / (X + Y)) + m * b * (Y / (X + Y)) := by ring
    _ ≤ l * a * 1 + m * b * min 1 (Y / X) := by gcongr
    _ = _ := by ring

end CriticalCollapse.O2Chain
