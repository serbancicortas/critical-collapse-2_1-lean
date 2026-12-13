module

public import CriticalCollapse.Proofs.O2Chain.BondiTransport

@[expose] public section

namespace CriticalCollapse.O2Chain

/-- Graph node O2-D2 (RR-63D-64C1 section 3.4(b)): the actual
inverse-square radius coefficient difference follows from the radius
difference and inverse-radius bounds, without a separate inverse-square
error assumption. -/
theorem o2D2_inverseSquareError {r re W : ℝ} (hr : r ≠ 0) (hre : re ≠ 0)
    (hW : 0 ≤ W) (hrW : |r⁻¹| ≤ W) (hreW : |re⁻¹| ≤ W) :
    |(re ^ 2)⁻¹ - (r ^ 2)⁻¹| ≤ 2 * W ^ 3 * |re - r| := by
  have hid : (re ^ 2)⁻¹ - (r ^ 2)⁻¹ =
      (r - re) * r⁻¹ * re⁻¹ * (re⁻¹ + r⁻¹) := by
    field_simp
    <;> ring
  have hsum : |re⁻¹ + r⁻¹| ≤ 2 * W :=
    (abs_add_le _ _).trans (by linarith only [hrW, hreW])
  rw [hid, abs_mul, abs_mul, abs_mul, abs_sub_comm r re]
  calc
    _ ≤ |re - r| * W * W * (2 * W) := by gcongr
    _ = _ := by ring

/-- Graph node O2-D2 (RR-O2 section 8.3(iii)): the ingoing
radius-quotient coefficient difference is controlled directly by the two
first-order radius differences. The smaller ordinary loss can therefore
be retained on this coefficient before multiplication by BTheta-prime. -/
theorem o2D2_ingoingQuotientError {r re ru rue : ℝ} (hr : r ≠ 0) (hre : re ≠ 0) :
    |rue / (2 * re) - ru / (2 * r)| ≤
      (|rue - ru| * |re⁻¹| + |ru| * |re - r| * |r⁻¹| * |re⁻¹|) / 2 := by
  have hid : rue / (2 * re) - ru / (2 * r) =
      ((rue - ru) * re⁻¹ + ru * (r - re) * r⁻¹ * re⁻¹) / 2 := by
    field_simp
    <;> ring
  rw [hid, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 2)
  simpa only [abs_mul, abs_sub_comm r re] using
    abs_add_le ((rue - ru) * re⁻¹) (ru * (r - re) * r⁻¹ * re⁻¹)

/-- Graph node O2-D2 (RR-63D-64C1 section 3.4(b)): the cubic
coefficient gamma r squared has its difference bound directly from the
lapse and radius differences. No difference of products is postulated. -/
theorem o2D2_cubicCoefficientError (γ γe r re : ℝ) :
    |γe * re ^ 2 - γ * r ^ 2| ≤
      |γe - γ| * re ^ 2 + |γ| * |re - r| * (|re| + |r|) := by
  have hid : γe * re ^ 2 - γ * r ^ 2 =
      (γe - γ) * re ^ 2 + γ * (re - r) * (re + r) := by ring
  rw [hid]
  calc
    _ ≤ |(γe - γ) * re ^ 2| + |γ * (re - r) * (re + r)| := abs_add_le _ _
    _ = |γe - γ| * re ^ 2 + |γ| * |re - r| * |re + r| := by
      simp only [abs_mul, abs_pow, sq_abs]
    _ ≤ _ := by gcongr; exact abs_add_le _ _

/-- Graph node O2-D2 (RR-63D-64C1 sections 3.2--3.5): derive the
source numerator and its difference from the scalar and ingoing-radius
clauses. The larger loss m remains confined to the second scalar amplitude.
This discharges the numerical numerator inputs of the refined S2 estimate. -/
theorem o2D2_sourceNumeratorBound {ru rue ψ ψe t te ε a b l m H : ℝ}
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hl : 0 ≤ l) (hlm : l ≤ m) (hH : 0 ≤ H)
    (hru : |ru| ≤ H) (hrue : |rue| ≤ H) (ht : |t| ≤ H * (a + b))
    (hdt : |te - (1 - ε) * t| ≤ H * ε * (l * a + m * b))
    (hdru : |rue - ru| ≤ H * ε * l) (hψ : |ψ| ≤ H * a)
    (hQ : |ψe - (1 - ε) * ψ| ≤ H * ε * l * a) :
    |ru * t + ψ| ≤ (H ^ 2 + H) * (a + b) ∧
    |rue * te + ψe - (1 - ε) * (ru * t + ψ)| ≤
      (2 * H ^ 2 + H) * ε * (l * a + m * b) := by
  have hm : 0 ≤ m := hl.trans hlm
  have hF : 0 ≤ l * a + m * b := by positivity
  have hscale : |1 - ε| ≤ 1 := by rw [abs_of_nonneg (by linarith only [hε1])]; linarith only [hε]
  have hUa : a ≤ a + b := by linarith only [hb]
  have hmix : l * (a + b) ≤ l * a + m * b := by
    nlinarith only [mul_le_mul_of_nonneg_right hlm hb]
  have hFa : l * a ≤ l * a + m * b := by
    linarith only [mul_nonneg hm hb]
  constructor
  · calc
      _ ≤ |ru * t| + |ψ| := abs_add_le _ _
      _ ≤ H * (H * (a + b)) + H * a := by
        rw [abs_mul]
        exact add_le_add (mul_le_mul hru ht (abs_nonneg _) hH) hψ
      _ ≤ _ := by
        nlinarith only [mul_le_mul_of_nonneg_left hUa hH]
  · have hid : rue * te + ψe - (1 - ε) * (ru * t + ψ) =
        rue * (te - (1 - ε) * t) +
          (1 - ε) * t * (rue - ru) + (ψe - (1 - ε) * ψ) := by ring
    rw [hid]
    calc
      _ ≤ |rue * (te - (1 - ε) * t)| + |(1 - ε) * t * (rue - ru)| +
          |ψe - (1 - ε) * ψ| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ H * (H * ε * (l * a + m * b)) +
          1 * (H * (a + b)) * (H * ε * l) + H * ε * l * a := by
        simp only [abs_mul]
        exact add_le_add (add_le_add
          (mul_le_mul hrue hdt (abs_nonneg _) hH)
          (mul_le_mul (mul_le_mul hscale ht (abs_nonneg _) zero_le_one) hdru
            (abs_nonneg _) (by positivity))) hQ
      _ ≤ _ := by
        nlinarith only [mul_le_mul_of_nonneg_left hmix
          (show 0 ≤ H ^ 2 * ε by positivity),
          mul_le_mul_of_nonneg_left hFa (show 0 ≤ H * ε by positivity)]

end CriticalCollapse.O2Chain
