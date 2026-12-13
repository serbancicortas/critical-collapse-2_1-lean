module

public import CriticalCollapse.Proofs.MiscBGB.CaseIConversion

@[expose] public section

namespace CriticalCollapse.MiscBGB

/-- IIF-BG case-I coordinate identity (II-F-CLOSE section 2.1):
the raw outgoing weight |v|^(c^2) is exactly |V|^(2n-1). -/
theorem caseI_outgoing_power {n : ℕ} (hn : 1 ≤ n) {a W : ℝ}
    (ha : a = 1 - 1 / (2 * (n : ℝ))) (hW : 0 < W) :
    (W ^ (2 * n)) ^ a = W ^ (2 * n - 1) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [← Real.rpow_natCast W (2 * n), ← Real.rpow_mul hW.le,
    ← Real.rpow_natCast W (2 * n - 1)]
  congr 1
  rw [ha]
  simp only [Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_sub (by omega : 1 ≤ 2 * n), Nat.cast_one]
  field_simp

/-- IIF-BG case-I geometry (II-F-CLOSE section 2.1(S4), section 5):
the actual Region I lower boundary implies X <= K^(-a) Y. The
coefficient retains the matching-curve constant; it is not replaced by 1. -/
theorem caseI_X_le_Y {n : ℕ} (hn : 4 ≤ n) {a U W K : ℝ}
    (ha : a = 1 - 1 / (2 * (n : ℝ))) (hU : 0 < U) (hU1 : U ≤ 1)
    (hW : 0 < W) (hK : 0 < K)
    (hRegionI : K * U ^ (a + 2) ≤ W ^ (2 * n)) :
    U ^ (a + 2) ≤ K ^ (-a) * W ^ (2 * n - 1) := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hf : 0 ≤ 1 / (2 * (n : ℝ)) := by positivity
  have hf1 : 1 / (2 * (n : ℝ)) ≤ 1 :=
    (div_le_one (by positivity)).2 (by linarith)
  have ha0 : 0 ≤ a := by linarith only [ha, hf1]
  have ha1 : a ≤ 1 := by linarith only [ha, hf]
  have hlow := Real.rpow_le_rpow (by positivity : 0 ≤ K * U ^ (a + 2)) hRegionI ha0
  rw [Real.mul_rpow hK.le (by positivity : 0 ≤ U ^ (a + 2)),
    ← Real.rpow_mul hU.le, caseI_outgoing_power (by omega : 1 ≤ n) ha hW] at hlow
  have hexp : (a + 2) * a ≤ a + 2 := by nlinarith
  have hpow := Real.rpow_le_rpow_of_exponent_ge hU hU1 hexp
  have hmul : K ^ a * U ^ (a + 2) ≤ W ^ (2 * n - 1) :=
    (mul_le_mul_of_nonneg_left hpow (by positivity)).trans hlow
  have hcancel : K ^ (-a) * K ^ a = 1 := by
    rw [← Real.rpow_add hK]
    simp
  have h := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ K ^ (-a))
  simpa only [← mul_assoc, hcancel, one_mul] using h

/-- IIF-BG denominator comparison (II-F-CLOSE section 2.1(S4)):
the raw gamma weight has the required X+Y denominator when X <= B Y. -/
theorem caseI_gamma_denominator {X Y B Z : ℝ}
    (hX : 0 ≤ X) (hY : 0 < Y) (hZ : 0 ≤ Z) (hXY : X ≤ B * Y) :
    Z / Y ≤ (1 + B) * Z / (X + Y) := by
  apply (div_le_div_iff₀ hY (by positivity : 0 < X + Y)).2
  nlinarith only [mul_le_mul_of_nonneg_left hXY hZ]

/-- IIF-BG case-I assembly (II-F-CLOSE section 2.1(S2)-(S4), (S6)):
the raw Region I lapse/gamma/scalar rows and the source Jacobian give
all four outgoing estimates, together with the lower radial Jacobian
used in the proof of IIF-GAM section 5. Constants precede every point;
this numerical conversion is a helper, not a replacement predecessor. -/
theorem iifBg_caseI_outgoing_bounds {n : ℕ} (hn : 4 ≤ n)
    {a U W K C O g rv pv : ℝ}
    (ha : a = 1 - 1 / (2 * (n : ℝ))) (hU : 0 < U) (hU1 : U ≤ 1)
    (hW : 0 < W) (hK : 0 < K) (hC : 0 ≤ C)
    (hRegionI : K * U ^ (a + 2) ≤ W ^ (2 * n))
    (hO : O ≤ C * (U / W ^ (2 * n)) ^ a)
    (hg : g ≤ C * (U / W ^ (2 * n)) ^ a)
    (hrv : (1 / 4 : ℝ) ≤ rv ∧ rv ≤ 3 / 4)
    (hpv : |pv| ≤ C * (U * W ^ (2 * n)) ^ (-1 / 2 : ℝ)) :
    let J := 2 * (n : ℝ) * W ^ (2 * n - 1)
    let X := U ^ (a + 2)
    let Y := W ^ (2 * n - 1)
    J * O ≤ (2 * (n : ℝ) * C) * U ^ a ∧
    J * rv ≤ (2 * (n : ℝ)) * (X + Y) ∧
    g ≤ ((1 + K ^ (-a)) * C) * U ^ a / (X + Y) ∧
    |J * pv| ≤ (2 * (n : ℝ) * C) * (W ^ (n - 1) * U ^ (-1 / 2 : ℝ) + U ^ (a + 1)) ∧
    ((n : ℝ) / (2 * (1 + K ^ (-a)))) * (X + Y) ≤ J * rv := by
  intro J X Y
  have hY : 0 < Y := by dsimp [Y]; positivity
  have hX : 0 < X := by dsimp [X]; positivity
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hXY : X ≤ K ^ (-a) * Y := caseI_X_le_Y hn ha hU hU1 hW hK hRegionI
  have hB : 0 < 1 + K ^ (-a) := by positivity
  have hJ : 0 < J := by dsimp [J]; positivity
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hh := iifBg_caseI_lapse hn ha hU (neg_neg_of_pos hW)
      (V := -W) (C := C) (O := O) (by simpa only [abs_neg, abs_of_pos hW] using hO)
    simpa only [abs_neg, abs_of_pos hW] using hh
  · have hh := mul_le_mul_of_nonneg_left hrv.2 hJ.le
    change 2 * (n : ℝ) * Y * rv ≤ 2 * (n : ℝ) * Y * (3 / 4) at hh
    change 2 * (n : ℝ) * Y * rv ≤ 2 * (n : ℝ) * (X + Y)
    nlinarith only [hh, mul_pos hnR hX, mul_pos hnR hY]
  · have hraw : g ≤ C * U ^ a / Y := by
      simpa only [Real.div_rpow hU.le (pow_nonneg hW.le _),
        caseI_outgoing_power (by omega : 1 ≤ n) ha hW, mul_div_assoc] using hg
    have hden := caseI_gamma_denominator hX.le hY
      (by positivity : 0 ≤ C * U ^ a) hXY
    exact hraw.trans (by simpa only [mul_assoc] using hden)
  · have hh := iifBg_caseI_scalar hn hU (neg_neg_of_pos hW)
      (V := -W) (C := C) (X := pv) (by simpa only [abs_neg, abs_of_pos hW] using hpv)
    simp only [abs_neg, abs_of_pos hW] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (by positivity)) (by positivity))
  · have hl : (n : ℝ) / 2 * Y ≤ J * rv := by
      have hh := mul_le_mul_of_nonneg_left hrv.1 hJ.le
      dsimp [J, Y] at hh ⊢
      nlinarith only [hh]
    apply le_trans ?_ hl
    have he : (n : ℝ) / (2 * (1 + K ^ (-a))) * (X + Y) =
        ((n : ℝ) / 2 * (X + Y)) / (1 + K ^ (-a)) := by
      field_simp
    rw [he]
    apply (div_le_iff₀ hB).2
    have hh := mul_le_mul_of_nonneg_left hXY (by positivity : 0 ≤ (n : ℝ) / 2)
    nlinarith only [hh]

end CriticalCollapse.MiscBGB
