module

public import CriticalCollapse.Proofs.Rii283.SliceIntegrals

@[expose] public section

namespace CriticalCollapse.Rii283

open Set MeasureTheory

/-- Graph node P:main-proposition-region-ii#preliminary-bounds-II
(arXiv v1 L.1608): the integrated outgoing comparison and source curve-radius data give
the sharp radius remainder, with an explicit point-independent coefficient. -/
lemma radius_remainder_from_slice_bound {q K A H X a b rC rB : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hK : 0 < K) (hA : 0 ≤ A) (hH : 0 ≤ H)
    (hX : 0 < X) (hX1 : X ≤ 1) (hb : b < 0)
    (ha : |a| = K * X ^ (q + 2)) (ha0 : a < 0)
    (hC : |rC - (a + X) / 2| ≤ A * X ^ (3 : ℕ))
    (hB : |rB - rC| ≤ H * ((b - a) + X ^ (q + 2) * (|a| ^ (1 - q) / (1 - q)))) :
    |rB - X / 2| ≤ (A + K / 2 + H * (K + K ^ (1 - q) / (1 - q))) * X ^ (q + 2) := by
  have hp3 : X ^ (3 : ℕ) ≤ X ^ (q + 2) := by
    rw [← Real.rpow_natCast]
    norm_num only [Nat.cast_ofNat]
    exact Real.rpow_le_rpow_of_exponent_ge hX hX1 (by linarith)
  have hp : X ^ ((q + 2) * (2 - q)) ≤ X ^ (q + 2) :=
    Real.rpow_le_rpow_of_exponent_ge hX hX1 (by nlinarith [mul_nonneg (by linarith : 0 ≤ q + 2) (by linarith : 0 ≤ 1 - q)])
  have hpower : X ^ (q + 2) * (|a| ^ (1 - q) / (1 - q)) ≤
      (K ^ (1 - q) / (1 - q)) * X ^ (q + 2) := by
    calc
      _ = (K ^ (1 - q) / (1 - q)) * X ^ ((q + 2) * (2 - q)) := by
        rw [ha, Real.mul_rpow hK.le (Real.rpow_nonneg hX.le _), ← Real.rpow_mul hX.le]
        have he : X ^ (q + 2) * X ^ ((q + 2) * (1 - q)) = X ^ ((q + 2) * (2 - q)) := by
          rw [← Real.rpow_add hX]
          congr 1
          ring
        rw [show X ^ (q + 2) * (K ^ (1 - q) * X ^ ((q + 2) * (1 - q)) / (1 - q)) =
          (K ^ (1 - q) / (1 - q)) * (X ^ (q + 2) * X ^ ((q + 2) * (1 - q))) by ring, he]
      _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)
  have hlen : b - a ≤ K * X ^ (q + 2) := by rw [← ha, abs_of_neg ha0]; linarith only [hb]
  have hdiff : |rB - rC| ≤ H * ((K + K ^ (1 - q) / (1 - q)) * X ^ (q + 2)) := by
    apply hB.trans
    apply mul_le_mul_of_nonneg_left _ hH
    nlinarith only [hlen, hpower]
  have htrace : |rC - X / 2| ≤ (A + K / 2) * X ^ (q + 2) := by
    calc
      _ = |(rC - (a + X) / 2) + a / 2| := by congr 1; ring
      _ ≤ |rC - (a + X) / 2| + |a / 2| := abs_add_le _ _
      _ ≤ A * X ^ 3 + |a| / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith only [hC]
      _ ≤ (A + K / 2) * X ^ (q + 2) := by
        rw [ha]
        nlinarith only [mul_le_mul_of_nonneg_left hp3 hA]
  calc
    |rB - X / 2| = |(rB - rC) + (rC - X / 2)| := by congr 1; ring
    _ ≤ |rB - rC| + |rC - X / 2| := abs_add_le _ _
    _ ≤ _ := by nlinarith only [hdiff, htrace]

/-- Graph node P:main-proposition-region-ii#preliminary-bounds-II
(arXiv v1 L.1612–1615): the lapse-radius product integral has order at least `|u|²`.
This is the uniform bound that enters the incoming radius derivative estimate. -/
lemma lapse_radius_slice_integral_bound {q K G R X a b : ℝ} {Ω r : ℝ → ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hK : 0 < K) (hG : 0 ≤ G) (hR : 0 ≤ R)
    (hX : 0 < X) (hX1 : X ≤ 1) (hab : a ≤ b) (hb : b < 0)
    (ha : |a| = K * X ^ (q + 2))
    (hcΩ : ContinuousOn Ω (Icc a b)) (hcr : ContinuousOn r (Icc a b))
    (hΩ : ∀ v ∈ Icc a b, |Ω v| ≤ G * X ^ q * |v| ^ (-q))
    (hr : ∀ v ∈ Icc a b, |r v| ≤ R * X) :
    |∫ v in a..b, Ω v * r v| ≤
      (G * R * K ^ (1 - q) / (1 - q)) * X ^ (2 : ℕ) := by
  have hk : ContinuousOn (fun v : ℝ => |v| ^ (-q)) (Icc a b) :=
    continuous_abs.continuousOn.rpow_const (fun v hv => Or.inl (abs_ne_zero.mpr (hv.2.trans_lt hb).ne))
  have hi := (hcΩ.mul hcr).abs.intervalIntegrable_of_Icc (μ := volume) hab
  have hmajor : IntervalIntegrable (fun v : ℝ => (G * R * X ^ (q + 1)) * |v| ^ (-q)) volume a b :=
    (continuousOn_const.mul hk).intervalIntegrable_of_Icc hab
  have hmono : (∫ v in a..b, |Ω v * r v|) ≤
      ∫ v in a..b, (G * R * X ^ (q + 1)) * |v| ^ (-q) := by
    apply intervalIntegral.integral_mono_on hab hi hmajor
    intro v hv
    change |Ω v * r v| ≤ _
    rw [abs_mul]
    have hh := mul_le_mul (hΩ v hv) (hr v hv) (abs_nonneg _) (by positivity)
    calc
      _ ≤ (G * X ^ q * |v| ^ (-q)) * (R * X) := hh
      _ = _ := by rw [Real.rpow_add hX, Real.rpow_one]; ring
  rw [intervalIntegral.integral_const_mul] at hmono
  have hp : X ^ (q + 1) * |a| ^ (1 - q) ≤ K ^ (1 - q) * X ^ (2 : ℕ) := by
    rw [ha, Real.mul_rpow hK.le (Real.rpow_nonneg hX.le _), ← Real.rpow_mul hX.le]
    rw [show X ^ (q + 1) * (K ^ (1 - q) * X ^ ((q + 2) * (1 - q))) =
      K ^ (1 - q) * (X ^ (q + 1) * X ^ ((q + 2) * (1 - q))) by ring, ← Real.rpow_add hX]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← Real.rpow_natCast]
    norm_num only [Nat.cast_ofNat]
    exact Real.rpow_le_rpow_of_exponent_ge hX hX1 (by nlinarith [sq_nonneg q])
  calc
    _ ≤ ∫ v in a..b, |Ω v * r v| := intervalIntegral.abs_integral_le_integral_abs hab
    _ ≤ (G * R * X ^ (q + 1)) * (∫ v in a..b, |v| ^ (-q)) := hmono
    _ ≤ (G * R * X ^ (q + 1)) * (|a| ^ (1 - q) / (1 - q)) :=
      mul_le_mul_of_nonneg_left (negative_power_integral_le hq1 hab hb) (by positivity)
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left hp (show 0 ≤ G * R / (1 - q) by positivity)
      convert hh using 1 <;> ring

end CriticalCollapse.Rii283
