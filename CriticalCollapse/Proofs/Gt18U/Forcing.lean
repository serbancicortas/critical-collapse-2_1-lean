module

public import CriticalCollapse.Proofs.Gt18U.BasicEstimates
public import CriticalCollapse.Proofs.Gt18U.SourceCoefficient

@[expose] public section

namespace CriticalCollapse.Gt18U

open Set DoubleNull Gt18p Gt18Fix.Analysis

/-- Graph node GT-18p (GENERAL-THEORY L.1250): explicit square-radius comparison coefficient K²/c. -/
theorem radius_sq_explicit {Λ d K c m : ℝ} (hK : 0 ≤ K) (hc : 0 < c)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (B : ControlledComparison Λ d K c m Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) :
    ∀ p ∈ CentreExt.centreTriangle 0 d, r₂ p ^ 2 ≤ (K ^ 2 / c) * r₁ p := by
  intro p hp
  have hr := B.comparison.right.2.2.2.1.of_le (show (2 : WithTop ℕ∞) ≤ 3 by norm_num)
  have hi := outgoing_difference_bound (hr.of_le (by norm_num)) B.comparison.right.2.1 B.radius_right.dv hp
  rw [B.comparison.regular_right.radiusZero p.1 ⟨hp.1, le_rfl, hp.2.1.trans hp.2.2⟩, sub_zero] at hi
  have hsq := mul_le_mul (B.radius_right.value p hp) hi (abs_nonneg (r₂ p)) hK
  have hj := mul_le_mul_of_nonneg_left (B.radius_lower p hp) (by positivity : 0 ≤ K ^ 2 / c)
  have he : (K ^ 2 / c) * (c * (p.2 - p.1)) = K * (K * (p.2 - p.1)) := by field_simp
  rw [he] at hj
  nlinarith only [hsq, hj, sq_abs (r₂ p)]

/-- GENERAL-THEORY L.1235: explicit common radius-time coefficient. -/
noncomputable def radiusCoefficient (K m : ℝ) : ℝ := K / m + K + 1

/-- Graph node GT-18p (GENERAL-THEORY L.1235): the six forcing coefficients
are bounded by K/m+K+1, with the outgoing log-lapse coefficient derived. -/
theorem radius_coefficients_explicit {Λ d K c m : ℝ} (hK : 0 ≤ K) (hm : 0 < m)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (B : ControlledComparison Λ d K c m Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) :
    ∀ p ∈ CentreExt.centreTriangle 0 d,
      |partialV (CentreExt.centreTriangle 0 d) (fun q => Real.log (Ω₁ q)) p| ≤ radiusCoefficient K m ∧
      |partialV (CentreExt.centreTriangle 0 d) r₂ p| ≤ radiusCoefficient K m ∧
      |partialV (CentreExt.centreTriangle 0 d) φ₁ p| ≤ radiusCoefficient K m ∧
      |partialV (CentreExt.centreTriangle 0 d) φ₂ p| ≤ radiusCoefficient K m ∧
      |Ω₁ p| ≤ radiusCoefficient K m ∧ |r₂ p| ≤ radiusCoefficient K m := by
  have hL : K ≤ radiusCoefficient K m := by unfold radiusCoefficient; linarith [div_nonneg hK hm.le]
  have hL' : K / m ≤ radiusCoefficient K m := by unfold radiusCoefficient; linarith
  intro p hp
  exact ⟨(log_partialV_bound hm B.comparison.left.2.1
      (B.comparison.left.2.2.1.of_le (by norm_num)) B.lapse_left.dv B.lapse_lower_left p hp).trans hL',
    (B.radius_right.dv p hp).trans hL, (B.scalar_left.dv p hp).trans hL,
    (B.scalar_right.dv p hp).trans hL, (B.lapse_left.value p hp).trans hL,
    (B.radius_right.value p hp).trans hL⟩

/-- GENERAL-THEORY L.1235, L.1250: explicit squared radius-time forcing coefficient. -/
noncomputable def forcingConstant (K c m : ℝ) : ℝ :=
  let L := radiusCoefficient K m
  let U := c⁻¹ * K + K + 1
  let A := L + U * L ^ 2 + 2 * parameterConstant K m * L * U
  3 * (A ^ 2 + L ^ 2 + 4 * L ^ 2 * (K ^ 2 / c))

/-- Graph node GT-18p (GENERAL-THEORY L.1250): explicit squared forcing bound. -/
theorem radiusTime_forcing_sq_explicit {Λ d k c m : ℝ} (hd : 0 < d) (hk : 0 ≤ k) (hc : 0 < c) (hm : 0 < m)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (BC : ControlledComparison Λ d k c m Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) :
    ∀ a ∈ Icc 0 d, ∀ s ∈ Icc 0 a, ∀ p ∈ pastTriangle s a,
      partialV (CentreExt.centreTriangle 0 d)
        (partialT (CentreExt.centreTriangle 0 d) (delta r₁ r₂)) p ^ 2 ≤
      forcingConstant k c m * ((radiusDerivativeMax (CentreExt.centreTriangle 0 d) r₁ r₂ s a +
        logLapseMax Ω₁ Ω₂ s a) ^ 2 +
        partialV (CentreExt.centreTriangle 0 d)
          (delta (fun q => Real.log (Ω₁ q)) (fun q => Real.log (Ω₂ q))) p ^ 2 +
        r₁ p * partialV (CentreExt.centreTriangle 0 d) (delta φ₁ φ₂) p ^ 2) := by
  let H := BC.comparison
  let D := CentreExt.centreTriangle 0 d
  let L := radiusCoefficient k m
  have hL : 0 ≤ L := by dsimp [L, radiusCoefficient]; positivity
  have hLb := radius_coefficients_explicit hk hm BC
  let N := c⁻¹
  have hN : 0 ≤ N := inv_nonneg.mpr hc.le
  have hNb := normalized_radius_explicit hd hc BC
  let R1 := k
  have hR1 : 0 ≤ R1 := hk
  have hR1b := BC.radius_left.value
  let J := k
  have hJ : 0 ≤ J := hk
  have hJb : ∀ p ∈ D, |delta Ω₁ Ω₂ p| ≤ J * |Real.log (Ω₁ p) - Real.log (Ω₂ p)| := by
    intro p hp
    exact lapse_difference_bound (H.left.2.2.2.2.2.1 p hp) (H.right.2.2.2.2.2.1 p hp)
      ((le_abs_self _).trans (BC.lapse_left.value p hp))
      ((le_abs_self _).trans (BC.lapse_right.value p hp))
  let R := k ^ 2 / c
  have hR : 0 ≤ R := by positivity
  have hRb := radius_sq_explicit hk hc BC
  let P := parameterConstant k m
  have hΛ : |Λ / 2| ≤ P := equation_parameter_bound hd hk hm BC
  have hP : 0 ≤ P := (abs_nonneg _).trans hΛ
  let U := N * R1 + J + 1
  have hU : 0 ≤ U := by dsimp [U]; positivity
  let A := L + U * L ^ 2 + 2 * P * L * U
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let Q := 3 * (A ^ 2 + L ^ 2 + 4 * L ^ 2 * R)
  intro a ha s hs p hp
  change _ ≤ Q * _
  have hr : ContDiffOn ℝ 2 (delta r₁ r₂) D :=
    (H.left.2.2.2.1.of_le (by norm_num)).sub (H.right.2.2.2.1.of_le (by norm_num))
  have hrdc := (contDiffOn_partialV (n := 1) hr H.left.2.1).continuousOn
  have hωdc := (H.left.2.2.1.log (fun q hq => (H.left.2.2.2.2.2.1 q hq).ne')).continuousOn.sub
    (H.right.2.2.1.log (fun q hq => (H.right.2.2.2.2.2.1 q hq).ne')).continuousOn
  let M := radiusDerivativeMax D r₁ r₂ s a
  let W := logLapseMax Ω₁ Ω₂ s a
  let X := M + W
  have hM := (componentMax_bounds ha hs hrdc).1
  have hW := (componentMax_bounds ha hs hωdc).1
  change 0 ≤ M at hM
  change 0 ≤ W at hW
  have hX : 0 ≤ X := add_nonneg hM hW
  have hpD : p ∈ D := ⟨hp.1, hp.2.2.1, hp.2.2.2.trans ha.2⟩
  have hr0 := H.regular_left.radiusNonneg p hpD
  obtain ⟨hωp, hrvp, hφ1p, hφ2p, hΩp, hr2p⟩ := hLb p hpD
  have hδrv : |partialV D (delta r₁ r₂) p| ≤ X :=
    ((componentMax_bounds ha hs hrdc).2 p hp).trans (le_add_of_nonneg_right hW)
  have hδr : |delta r₁ r₂ p| ≤ U * X := by
    by_cases he : p.1 = p.2
    · have ep : p = (p.1, p.1) := by ext <;> simp [he]
      have hz : delta r₁ r₂ p = 0 := by
        rw [ep]
        simp [delta, H.regular_left.radiusZero p.1 ⟨hp.1, le_rfl, hp.2.2.1.trans (hp.2.2.2.trans ha.2)⟩,
          H.regular_right.radiusZero p.1 ⟨hp.1, le_rfl, hp.2.2.1.trans (hp.2.2.2.trans ha.2)⟩]
      rw [hz, abs_zero]; positivity
    have hrp := H.radius_left_positive p hpD (lt_of_le_of_ne hp.2.2.1 he)
    have hn := (div_le_iff₀ hrp).1 (hNb a ha s hs p hp)
    have hb : r₁ p ≤ R1 := (le_abs_self _).trans (hR1b p hpD)
    have hm := mul_le_mul_of_nonneg_left hb (mul_nonneg hN hM)
    have hNR : N * R1 ≤ U := by dsimp [U]; linarith
    calc
      _ ≤ N * R1 * M := by nlinarith
      _ ≤ U * X := mul_le_mul hNR (le_add_of_nonneg_right hW) hM hU
  have hδΩ : |delta Ω₁ Ω₂ p| ≤ U * X := by
    have hh := (hJb p hpD).trans (mul_le_mul_of_nonneg_left ((componentMax_bounds ha hs hωdc).2 p hp) hJ)
    have hJU : J ≤ U := by dsimp [U]; nlinarith [mul_nonneg hN hR1]
    exact hh.trans (mul_le_mul hJU (le_add_of_nonneg_left hM) hW hU)
  let z := partialV D (delta (fun q => Real.log (Ω₁ q)) (fun q => Real.log (Ω₂ q))) p
  let w := r₂ p * partialV D (delta φ₁ φ₂) p
  have hb : |partialV D (partialT D (delta r₁ r₂)) p| ≤ A * X + L * |z| + 2 * L * |w| := by
    rw [gt18p_radiusTime_forcing hd H hpD]
    have htri := abs_add_le
      (partialV D (fun q => Real.log (Ω₁ q)) p * partialV D (delta r₁ r₂) p +
        z * partialV D r₂ p - delta r₁ r₂ p * partialV D φ₁ p ^ 2 -
        w * (partialV D φ₁ p + partialV D φ₂ p))
      ((Λ / 2) * (Ω₁ p * delta r₁ r₂ p + r₂ p * delta Ω₁ Ω₂ p))
    have hmain : |partialV D (fun q => Real.log (Ω₁ q)) p * partialV D (delta r₁ r₂) p +
        z * partialV D r₂ p - delta r₁ r₂ p * partialV D φ₁ p ^ 2 -
        w * (partialV D φ₁ p + partialV D φ₂ p)| ≤
        L * X + |z| * L + U * X * L ^ 2 + |w| * (L + L) := by
      calc
        _ ≤ |partialV D (fun q => Real.log (Ω₁ q)) p * partialV D (delta r₁ r₂) p| +
            |z * partialV D r₂ p| + |delta r₁ r₂ p * partialV D φ₁ p ^ 2| +
            |w * (partialV D φ₁ p + partialV D φ₂ p)| :=
          abs_add_sub_sub _ _ _ _
        _ ≤ _ := by
          simp only [abs_mul, abs_pow]
          gcongr
          exact (abs_add_le _ _).trans (add_le_add hφ1p hφ2p)
    have hlast : |(Λ / 2) * (Ω₁ p * delta r₁ r₂ p + r₂ p * delta Ω₁ Ω₂ p)| ≤
        P * (L * (U * X) + L * (U * X)) := by
      rw [abs_mul]
      calc
        _ ≤ |Λ / 2| * (L * (U * X) + L * (U * X)) := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          exact (abs_add_le _ _).trans (by simp only [abs_mul]; gcongr)
        _ ≤ _ := by gcongr
    have heq : r₂ p * (partialV D φ₁ p + partialV D φ₂ p) * partialV D (delta φ₁ φ₂) p =
        w * (partialV D φ₁ p + partialV D φ₂ p) := by dsimp [w]; ring
    rw [heq]
    exact (htri.trans (add_le_add hmain hlast)).trans_eq (by dsimp [A]; ring)
  have hw : w ^ 2 ≤ R * (r₁ p * partialV D (delta φ₁ φ₂) p ^ 2) := by
    dsimp [w]
    simpa only [mul_pow, mul_assoc] using
      mul_le_mul_of_nonneg_right (hRb p hpD) (sq_nonneg (partialV D (delta φ₁ φ₂) p))
  have hEn : 0 ≤ r₁ p * partialV D (delta φ₁ φ₂) p ^ 2 := mul_nonneg hr0 (sq_nonneg _)
  exact force_square_bound hR hEn hb hw

end CriticalCollapse.Gt18U
