module

public import CriticalCollapse.Proofs.O2Chain.RefinedRadialDifference

@[expose] public section

namespace CriticalCollapse.O2Chain

/-- Graph node O2-D2 (RR-63D-64C1 §3.4): the common-chart scalar and
outgoing radius rows yield the two Bondi scalar amplitudes and their
refined relative difference. The outgoing-amplitude loss stays on the
term containing the outgoing profile. -/
theorem o2D2_scalarComparison
    {d de f fe X Y a b l m ε L H : ℝ}
    (hX : 0 < X) (hY : 0 ≤ Y) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hl : 0 ≤ l) (hlm : l ≤ m) (hε : ε ∈ Set.Icc 0 1)
    (hL : 0 < L) (hH : 0 ≤ H)
    (hd : L * (X + Y) ≤ d) (hde : L * (X + Y) ≤ de)
    (hδd : |de - d| ≤ H * ε * l * (X + Y))
    (hf : |f| ≤ H * (a * X + b * Y)) (hfe : |fe| ≤ H * (a * X + b * Y))
    (hδf : |fe - (1 - ε) * f| ≤ H * ε * (l * a * X + m * b * Y)) :
    let A := a + b * min 1 (Y / X)
    |f / d| ≤ (H / L) * A ∧ |fe / de| ≤ (H / L) * A ∧
      |fe / de - (1 - ε) * (f / d)| ≤
        (H / L + (H / L) ^ 2) * ε * (l * a + m * b * min 1 (Y / X)) := by
  intro A
  have hXY := add_pos_of_pos_of_nonneg hX hY
  have hden : 0 < L * (X + Y) := mul_pos hL hXY
  have hd0 := hden.trans_le hd
  have hde0 := hden.trans_le hde
  have hε0 := hε.1
  have hm := hl.trans hlm
  have hquot {v u : ℝ} (hu : L * (X + Y) ≤ u) (hv : |v| ≤ H * (a * X + b * Y)) :
      |v / u| ≤ H / L * A := by
    rw [abs_div, abs_of_pos (hden.trans_le hu)]
    calc
      _ ≤ H * (a * X + b * Y) / (L * (X + Y)) :=
        div_le_div₀ ((abs_nonneg _).trans hv) hv hden hu
      _ = H / L * ((a * X + b * Y) / (X + Y)) := by field_simp
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (div_nonneg hH hL.le)
        simpa only [one_mul, A] using
          (o2D2_refinedProfileQuotient hX hY ha hb zero_le_one zero_le_one)
  have hf' := hquot hd hf
  refine ⟨hf', hquot hde hfe, ?_⟩
  have hδf' : |(fe - (1 - ε) * f) / de| ≤
      H / L * ε * (l * a + m * b * min 1 (Y / X)) := by
    rw [abs_div, abs_of_pos hde0]
    calc
      _ ≤ H * ε * (l * a * X + m * b * Y) / (L * (X + Y)) :=
        div_le_div₀ ((abs_nonneg _).trans hδf) hδf hden hde
      _ = H / L * ε * ((l * a * X + m * b * Y) / (X + Y)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (o2D2_refinedProfileQuotient hX hY ha hb hl hm)
        (by positivity)
  have hδd' : |(de - d) / de| ≤ H / L * ε * l := by
    rw [abs_div, abs_of_pos hde0]
    calc
      _ ≤ H * ε * l * (X + Y) / (L * (X + Y)) :=
        div_le_div₀ ((abs_nonneg _).trans hδd) hδd hden hde
      _ = _ := by field_simp
  have hscale : |1 - ε| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.mpr hε.2)]; linarith
  have hmin : 0 ≤ min 1 (Y / X) := le_min zero_le_one (div_nonneg hY hX.le)
  have hmix : A * l ≤ l * a + m * b * min 1 (Y / X) := by
    dsimp only [A]
    nlinarith only [mul_le_mul_of_nonneg_right hlm (mul_nonneg hb hmin)]
  rw [show fe / de - (1 - ε) * (f / d) = (fe - (1 - ε) * f) / de -
      (1 - ε) * (f / d) * ((de - d) / de) by field_simp; ring]
  calc
    _ ≤ |(fe - (1 - ε) * f) / de| + |1 - ε| * |f / d| * |(de - d) / de| := by
      simpa only [abs_mul] using
        abs_sub ((fe - (1 - ε) * f) / de) ((1 - ε) * (f / d) * ((de - d) / de))
    _ ≤ H / L * ε * (l * a + m * b * min 1 (Y / X)) + 1 * (H / L * A) * (H / L * ε * l) :=
      add_le_add hδf' (mul_le_mul (mul_le_mul hscale hf' (abs_nonneg _) zero_le_one) hδd'
        (abs_nonneg _) (by positivity))
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hmix (show 0 ≤ (H / L) ^ 2 * ε by positivity)
      linarith only [h]

end CriticalCollapse.O2Chain
