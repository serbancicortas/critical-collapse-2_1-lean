module

public import CriticalCollapse.Proofs.MiscBGB.FirstStripIntegration

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set MeasureTheory intervalIntegral

/-- First-strip scalar transport (II-F-CLOSE §4.5). A positive
characteristic segment stays away from the singular endpoint of a real
power. -/
theorem firstStrip_continuousOn_rpow {s U d : ℝ} (hs : 0 < s) :
    ContinuousOn (fun x : ℝ => x ^ d) (Icc s U) :=
  fun x hx => (Real.continuousAt_rpow_const x d
    (.inl (ne_of_gt (hs.trans_le hx.1)))).continuousWithinAt

/-- First-strip scalar transport (II-F-CLOSE §4.5). Integrating a
positive-power primitive costs its value at the upper endpoint. -/
theorem firstStrip_integral_power_upper {s U d : ℝ} (hs : 0 < s)
    (_hsU : s ≤ U) (hd : 0 < d) :
    (∫ x in s..U, x ^ (d - 1)) ≤ d⁻¹ * U ^ d := by
  have he : -1 < d - 1 := by linarith only [hd]
  rw [integral_rpow (Or.inl he), sub_add_cancel, div_eq_mul_inv, mul_comm _ d⁻¹]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)

/-- First-strip scalar transport (II-F-CLOSE §4.5, fourth bulk G row).
The negative-power primitive instead costs its value at the matching
endpoint, where the outgoing width is known. -/
theorem firstStrip_integral_power_lower {s U d : ℝ} (hs : 0 < s)
    (hsU : s ≤ U) (hd : 0 < d) :
    (∫ x in s..U, x ^ (-d - 1)) ≤ d⁻¹ * s ^ (-d) := by
  have hU := hs.trans_le hsU
  have he : -d - 1 ≠ -1 := by linarith only [hd]
  have hz : (0 : ℝ) ∉ Set.uIcc s U := by
    rw [uIcc_of_le hsU]
    intro hz
    exact hs.not_ge hz.1
  rw [integral_rpow (Or.inr ⟨he, hz⟩), sub_add_cancel, div_neg, ← neg_div, neg_sub,
    div_eq_mul_inv, mul_comm _ d⁻¹]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)

/-- First-strip scalar transport (II-F-CLOSE §4.5, equations
(4.5.3)–(4.5.4)). A primitive with exponent d > 0 has a controlled
contribution after multiplying by the incoming radius factor. -/
theorem firstStrip_scaled_integral_power_upper {s U d k : ℝ}
    (hs : 0 < s) (hsU : s ≤ U) (hU1 : U ≤ 1)
    (hd : 0 < d) (hk : k ≤ d - 1 / 2) :
    U ^ (-1 / 2 : ℝ) * (∫ x in s..U, x ^ (d - 1)) ≤ d⁻¹ * U ^ k := by
  have hU := hs.trans_le hsU
  calc
    _ ≤ U ^ (-1 / 2 : ℝ) * (d⁻¹ * U ^ d) :=
      mul_le_mul_of_nonneg_left (firstStrip_integral_power_upper hs hsU hd) (by positivity)
    _ = d⁻¹ * U ^ (d - 1 / 2) := by
      rw [show d - 1 / 2 = (-1 / 2 : ℝ) + d by ring, Real.rpow_add hU]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hU hU1 hk) (by positivity)

/-- First-strip scalar transport (II-F-CLOSE §4.5, fourth bulk G row).
The source lower matching width eliminates the negative power at the
lower endpoint with no outgoing-coordinate loss. -/
theorem iifPhi_P_lower_bulk {s U d g W Y Z : ℝ}
    (hs : 0 < s) (hsU : s ≤ U) (hU1 : U ≤ 1)
    (hd : 0 < d) (hg : d ≤ g) (hZ : 0 ≤ Z) (hW : 0 ≤ W) (hY : 0 ≤ Y)
    (hWidth : Y ≤ W * Z * s ^ g) :
    U ^ (-1 / 2 : ℝ) * (Y * ∫ x in s..U, x ^ (-d - 1)) ≤
      (Z * d⁻¹) * (W * U ^ (-1 / 2 : ℝ)) := by
  have hU := hs.trans_le hsU
  have hp : s ^ g * s ^ (-d) ≤ 1 := by
    rw [← Real.rpow_add hs]
    exact Real.rpow_le_one hs.le (hsU.trans hU1) (by linarith only [hg])
  calc
    _ ≤ U ^ (-1 / 2 : ℝ) * (Y * (d⁻¹ * s ^ (-d))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (firstStrip_integral_power_lower hs hsU hd) hY)
        (by positivity)
    _ ≤ U ^ (-1 / 2 : ℝ) * ((W * Z * s ^ g) * (d⁻¹ * s ^ (-d))) := by
      gcongr
    _ = (Z * d⁻¹) * (W * U ^ (-1 / 2 : ℝ)) * (s ^ g * s ^ (-d)) := by ring
    _ ≤ _ := by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hp (by positivity :
        0 ≤ (Z * d⁻¹) * (W * U ^ (-1 / 2 : ℝ)))

/-- First-strip scalar transport (II-F-CLOSE §4.5, Q coupling).
The outgoing width absorbs the power of |V| in the outgoing part
of the radius coefficient. -/
theorem iifPhi_P_coupling_width {s U d g W Y Z : ℝ}
    (hs : 0 < s) (hsU : s ≤ U) (hU1 : U ≤ 1)
    (hd : 0 < d) (hg : 0 ≤ g + d) (hZ : 0 ≤ Z) (hW : 0 ≤ W) (hY : 0 ≤ Y)
    (hWidth : Y ≤ W * Z * U ^ g) :
    U ^ (-1 / 2 : ℝ) * (Y * ∫ x in s..U, x ^ (d - 1)) ≤
      (Z * d⁻¹) * (W * U ^ (-1 / 2 : ℝ)) := by
  have hU := hs.trans_le hsU
  have hp : U ^ g * U ^ d ≤ 1 := by
    rw [← Real.rpow_add hU]
    exact Real.rpow_le_one hU.le hU1 hg
  calc
    _ ≤ U ^ (-1 / 2 : ℝ) * (Y * (d⁻¹ * U ^ d)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (firstStrip_integral_power_upper hs hsU hd) hY)
        (by positivity)
    _ ≤ U ^ (-1 / 2 : ℝ) * ((W * Z * U ^ g) * (d⁻¹ * U ^ d)) := by
      gcongr
    _ = (Z * d⁻¹) * (W * U ^ (-1 / 2 : ℝ)) * (U ^ g * U ^ d) := by ring
    _ ≤ _ := by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hp (by positivity :
        0 ≤ (Z * d⁻¹) * (W * U ^ (-1 / 2 : ℝ)))

/-- First-strip scalar transport (II-F-CLOSE §4.5, equation (4.5.2)).
Propagating the matching datum loses only the stated logarithm in
the outgoing profile. The factor multiplying that profile cancels
the matching endpoint half power. -/
theorem iifPhi_P_curve_propagation {s U a theta eps C W ell P : ℝ}
    (hs : 0 < s) (hsU : s ≤ U) (he : 0 ≤ eps) (hC : 0 ≤ C)
    (hExp : 0 ≤ a + 1 - 2 * theta)
    (hP : |P| ≤ C * eps *
      (s ^ (a + 1 - 2 * theta) + ell * W * s ^ (-1 / 2 : ℝ))) :
    (U ^ (-1 / 2 : ℝ) * s ^ (1 / 2 : ℝ)) * |P| ≤
      C * eps * (U ^ (a + 1 - 2 * theta) + ell * W * U ^ (-1 / 2 : ℝ)) := by
  have hU := hs.trans_le hsU
  have hPow := Real.rpow_le_rpow hs.le hsU hExp
  have hRatio : U ^ (-1 / 2 : ℝ) * s ^ (1 / 2 : ℝ) ≤ 1 := by
    calc
      _ ≤ U ^ (-1 / 2 : ℝ) * U ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs.le hsU (by norm_num)) (by positivity)
      _ = _ := by rw [← Real.rpow_add hU]; norm_num
  have hProd : (U ^ (-1 / 2 : ℝ) * s ^ (1 / 2 : ℝ)) *
      s ^ (a + 1 - 2 * theta) ≤ U ^ (a + 1 - 2 * theta) :=
    (mul_le_of_le_one_left (by positivity) hRatio).trans hPow
  have hCancel : s ^ (1 / 2 : ℝ) * s ^ (-1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add hs]
    norm_num
  apply (mul_le_mul_of_nonneg_left hP (by positivity)).trans
  calc
    _ = C * eps * ((U ^ (-1 / 2 : ℝ) * s ^ (1 / 2 : ℝ)) *
          s ^ (a + 1 - 2 * theta) +
        ell * W * U ^ (-1 / 2 : ℝ) * (s ^ (1 / 2 : ℝ) * s ^ (-1 / 2 : ℝ))) := by ring
    _ ≤ _ := by
      rw [hCancel, mul_one]
      exact mul_le_mul_of_nonneg_left (add_le_add_left hProd _) (mul_nonneg hC he)

/-- First-strip scalar transport (II-F-CLOSE §4.5, (4.5.3)–(4.5.4)).
All six radius-weighted bulk profiles integrate against the source
widths. The five upper-endpoint powers and the single lower-endpoint
power contribute the same two weights as the source bulk estimate. -/
theorem iifPhi_P_bulk_profiles
    {s U a theta W Y Z g G : ℝ}
    (hs : 0 < s) (hsU : s ≤ U) (hU1 : U ≤ 1)
    (ha : 7/8 ≤ a) (ht : 0 ≤ theta) (ht8 : theta ≤ 1/8)
    (hZ : 0 ≤ Z) (hW : 0 ≤ W) (hY : 0 ≤ Y)
    (hg : 0 ≤ g) (hG : 1/2 + theta ≤ G)
    (hWidthUpper : Y ≤ W * Z * U ^ g) (hWidthLower : Y ≤ W * Z * s ^ G) :
    let q := (a - 1) / 2 - 2 * theta
    let target := U ^ (a + 1 - theta) + W * U ^ (-1 / 2 : ℝ)
    U ^ (-1 / 2 : ℝ) *
      (∫ x in s..U, (x ^ (a + 3 / 2 + q) + Y * x ^ (q - 1 / 2)) +
        (W * x ^ (a - theta) + x ^ (2*a + 3 / 2 - theta) +
          x ^ (a + 1 / 2 - theta) + Y * x ^ (-(3 / 2) - theta))) ≤
      ((a+5/2+q)⁻¹ + Z*(q+1/2)⁻¹ + (a+1-theta)⁻¹ + (2*a+5/2-theta)⁻¹ +
        (a+3/2-theta)⁻¹ + Z*(1/2+theta)⁻¹) * target := by
  intro q target
  have hU := hs.trans_le hsU
  have hq : -1/2 < q := by
    dsimp [q]
    linarith only [ha, ht8]
  have hA : 0 < a+5/2+q := by linarith only [hq,ha]
  have hB : 0 < q+1/2 := by linarith only [hq]
  have hC : 0 < a+1-theta := by linarith only [ha,ht8]
  have hD : 0 < 2*a+5/2-theta := by linarith only [ha,ht8]
  have hE : 0 < a+3/2-theta := by linarith only [ha,ht8]
  have hF : 0 < 1/2+theta := by linarith only [ht]
  have h₁ := firstStrip_scaled_integral_power_upper hs hsU hU1 hA
    (show a+1-theta ≤ a+5/2+q-1/2 by linarith only [hq,ht])
  rw [show a+5/2+q-1 = a+3/2+q by ring] at h₁
  have h₂ := iifPhi_P_coupling_width hs hsU hU1 hB (by linarith only [hg,hB])
    hZ hW hY hWidthUpper
  rw [show q+1/2-1 = q-1/2 by ring] at h₂
  have h₃ := firstStrip_scaled_integral_power_upper hs hsU hU1 hC
    (show -1/2 ≤ a+1-theta-1/2 by linarith only [hC])
  rw [show a+1-theta-1 = a-theta by ring] at h₃
  have h₃' : U ^ (-1 / 2 : ℝ) * (W * ∫ x in s..U, x ^ (a-theta)) ≤
      (a+1-theta)⁻¹ * (W * U ^ (-1 / 2 : ℝ)) := by
    convert mul_le_mul_of_nonneg_left h₃ hW using 1 <;> ring
  have h₄ := firstStrip_scaled_integral_power_upper hs hsU hU1 hD
    (show a+1-theta ≤ 2*a+5/2-theta-1/2 by linarith only [ha])
  rw [show 2*a+5/2-theta-1 = 2*a+3/2-theta by ring] at h₄
  have h₅ := firstStrip_scaled_integral_power_upper hs hsU hU1 hE
    (show a+1-theta ≤ a+3/2-theta-1/2 by ring_nf; exact le_rfl)
  rw [show a+3/2-theta-1 = a+1/2-theta by ring] at h₅
  have h₆ := iifPhi_P_lower_bulk hs hsU hU1 hF hG hZ hW hY hWidthLower
  rw [show -(1/2+theta)-1 = -(3/2)-theta by ring] at h₆
  have hi (d : ℝ) : IntervalIntegrable (fun x : ℝ => x ^ d) volume s U :=
    (firstStrip_continuousOn_rpow hs).intervalIntegrable_of_Icc hsU
  have h12 := (hi (a+3/2+q)).add ((hi (q-1/2)).const_mul Y)
  have h34 := ((hi (a-theta)).const_mul W).add (hi (2*a+3/2-theta))
  have h345 := h34.add (hi (a+1/2-theta))
  have h6 := (hi (-(3/2)-theta)).const_mul Y
  rw [integral_add h12 (h345.add h6), integral_add (hi _) ((hi _).const_mul Y),
    integral_add h345 h6, integral_add h34 (hi _),
    integral_add ((hi _).const_mul W) (hi _)]
  simp only [intervalIntegral.integral_const_mul]
  have hTarget₁ : U ^ (a+1-theta) ≤ target := by dsimp [target]; exact le_add_of_nonneg_right (by positivity)
  have hTarget₂ : W * U ^ (-1/2:ℝ) ≤ target := by dsimp [target]; exact le_add_of_nonneg_left (by positivity)
  have w₁ := h₁.trans (mul_le_mul_of_nonneg_left hTarget₁ (inv_nonneg.mpr hA.le))
  have w₂ := h₂.trans (mul_le_mul_of_nonneg_left hTarget₂ (by positivity : 0 ≤ Z*(q+1/2)⁻¹))
  have w₃ := h₃'.trans (mul_le_mul_of_nonneg_left hTarget₂ (inv_nonneg.mpr hC.le))
  have w₄ := h₄.trans (mul_le_mul_of_nonneg_left hTarget₁ (inv_nonneg.mpr hD.le))
  have w₅ := h₅.trans (mul_le_mul_of_nonneg_left hTarget₁ (inv_nonneg.mpr hE.le))
  have w₆ := h₆.trans (mul_le_mul_of_nonneg_left hTarget₂ (by positivity : 0 ≤ Z*(1/2+theta)⁻¹))
  nlinarith only [w₁,w₂,w₃,w₄,w₅,w₆]

end CriticalCollapse.MiscBGB
