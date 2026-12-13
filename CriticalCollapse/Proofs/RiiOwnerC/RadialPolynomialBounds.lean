module

public import CriticalCollapse.Proofs.RiiOwnerC.RadiusIdentities
public import CriticalCollapse.Proofs.RiiOwnerC.FourthRadius

@[expose] public section

namespace CriticalCollapse.RiiOwnerC

/-- Auxiliary algebra for #r-third-derivatives (arXiv v1 L.1833): all four
terms of the differentiated Raychaudhuri polynomial, with a common input
constant at least one. The weights are arbitrary nonnegative real numbers. -/
theorem radiusThird_polynomial_bound {r rv rvv pv pvv lv lvv X C H1 H2 P1 P2 W1 W2 : ℝ}
    (hC : 1 ≤ C) (hX : 0 ≤ X)
    (hH1 : 0 ≤ H1) (hH2 : 0 ≤ H2) (hP1 : 0 ≤ P1) (_hP2 : 0 ≤ P2)
    (hW1 : 0 ≤ W1) (hW2 : 0 ≤ W2)
    (hr : |r| ≤ C * X) (hrv : |rv| ≤ C * H1) (hrvv : |rvv| ≤ C * H2)
    (hpv : |pv| ≤ C * P1) (hpvv : |pvv| ≤ C * P2)
    (hlv : |lv| ≤ C * W1) (hlvv : |lvv| ≤ C * W2) :
    |lvv * rv + lv * rvv - rv * pv ^ 2 - 2 * r * pv * pvv| ≤
      C ^ 3 * (W2 * H1 + W1 * H2 + H1 * P1 ^ 2 + 2 * X * P1 * P2) := by
  have hC0 : 0 ≤ C := by linarith
  have hC23 : C ^ 2 ≤ C ^ 3 := by nlinarith only [mul_nonneg (sq_nonneg C) (sub_nonneg.2 hC)]
  calc
    _ ≤ |lvv * rv| + |lv * rvv| + |rv * pv ^ 2| + |2 * r * pv * pvv| := by
      have h1 := abs_sub (lvv * rv + lv * rvv - rv * pv ^ 2) (2 * r * pv * pvv)
      have h2 := abs_sub (lvv * rv + lv * rvv) (rv * pv ^ 2)
      linarith only [h1, h2, abs_add_le (lvv * rv) (lv * rvv)]
    _ = |lvv| * |rv| + |lv| * |rvv| + |rv| * |pv| ^ 2 + 2 * |r| * |pv| * |pvv| := by
      simp only [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ (C * W2) * (C * H1) + (C * W1) * (C * H2) +
        (C * H1) * (C * P1) ^ 2 + 2 * (C * X) * (C * P1) * (C * P2) := by
      gcongr
    _ = C ^ 2 * (W2 * H1 + W1 * H2) + C ^ 3 * (H1 * P1 ^ 2 + 2 * X * P1 * P2) := by ring
    _ ≤ C ^ 3 * (W2 * H1 + W1 * H2) + C ^ 3 * (H1 * P1 ^ 2 + 2 * X * P1 * P2) := by
      gcongr
    _ = _ := by ring

/-- Auxiliary unweighting for the scalar estimates (arXiv v1 L.1802,L.1788):
a quantitative radius lower bound removes the square-root weight with
an explicit coefficient, without any field-dependent choice. -/
theorem unweight_sqrt_bound {r X κ f B : ℝ} (hX : 0 < X) (hκ : 0 < κ)
    (hr : κ * X ≤ r) (hf : |Real.sqrt r * f| ≤ B) :
    |f| ≤ κ ^ (-1/2 : ℝ) * X ^ (-1/2 : ℝ) * B := by
  have hrp : 0 < r := (mul_pos hκ hX).trans_le hr
  have hs : 0 < Real.sqrt r := Real.sqrt_pos.2 hrp
  have hi : (Real.sqrt r)⁻¹ ≤ κ ^ (-1/2 : ℝ) * X ^ (-1/2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one (r ^ (1/2 : ℝ)),
      ← Real.rpow_mul hrp.le]
    norm_num only [mul_neg, mul_one, neg_div]
    have hh := Real.rpow_le_rpow_of_nonpos (mul_pos hκ hX) hr (by norm_num : (-1/2 : ℝ) ≤ 0)
    simpa only [Real.mul_rpow hκ.le hX.le, neg_div] using hh
  calc
    |f| = (Real.sqrt r)⁻¹ * |Real.sqrt r * f| := by
      rw [abs_mul, abs_of_pos hs, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
    _ ≤ (κ ^ (-1/2 : ℝ) * X ^ (-1/2 : ℝ)) * B := by
      exact mul_le_mul hi hf (abs_nonneg _) (by positivity)

/-- Auxiliary algebra for #dV4-r (arXiv v1 L.1874--1818): the seven terms
of the twice differentiated Raychaudhuri polynomial with a common coefficient.
No fourth scalar or lapse jet is required. -/
theorem radiusFourth_polynomial_bound
    {r rv rvv rvvv pv pvv pvvv lv lvv lvvv X C H1 H2 H3 P1 P2 P3 W1 W2 W3 : ℝ}
    (hC : 1 ≤ C) (hX : 0 ≤ X)
    (hH1 : 0 ≤ H1) (hH2 : 0 ≤ H2) (hH3 : 0 ≤ H3)
    (hP1 : 0 ≤ P1) (_hP2 : 0 ≤ P2) (_hP3 : 0 ≤ P3)
    (hW1 : 0 ≤ W1) (hW2 : 0 ≤ W2) (hW3 : 0 ≤ W3)
    (hr : |r| ≤ C * X) (hrv : |rv| ≤ C * H1) (hrvv : |rvv| ≤ C * H2)
    (hrvvv : |rvvv| ≤ C * H3) (hpv : |pv| ≤ C * P1)
    (hpvv : |pvv| ≤ C * P2) (hpvvv : |pvvv| ≤ C * P3)
    (hlv : |lv| ≤ C * W1) (hlvv : |lvv| ≤ C * W2) (hlvvv : |lvvv| ≤ C * W3) :
    |lvvv*rv + 2*lvv*rvv + lv*rvvv - rvv*pv^2 - 4*rv*pv*pvv - 2*r*pvv^2 - 2*r*pv*pvvv| ≤
      C^3 * (W3*H1 + 2*W2*H2 + W1*H3 + H2*P1^2 + 4*H1*P1*P2 + 2*X*P2^2 + 2*X*P1*P3) := by
  have hC0 : 0 ≤ C := by linarith
  have hC23 : C^2 ≤ C^3 := by nlinarith only [mul_nonneg (sq_nonneg C) (sub_nonneg.2 hC)]
  calc
    _ ≤ |lvvv*rv| + |2*lvv*rvv| + |lv*rvvv| + |rvv*pv^2| +
        |4*rv*pv*pvv| + |2*r*pvv^2| + |2*r*pv*pvvv| := by
      have h1 := abs_sub (lvvv*rv + 2*lvv*rvv + lv*rvvv - rvv*pv^2 - 4*rv*pv*pvv - 2*r*pvv^2) (2*r*pv*pvvv)
      have h2 := abs_sub (lvvv*rv + 2*lvv*rvv + lv*rvvv - rvv*pv^2 - 4*rv*pv*pvv) (2*r*pvv^2)
      have h3 := abs_sub (lvvv*rv + 2*lvv*rvv + lv*rvvv - rvv*pv^2) (4*rv*pv*pvv)
      have h4 := abs_sub (lvvv*rv + 2*lvv*rvv + lv*rvvv) (rvv*pv^2)
      linarith only [h1, h2, h3, h4, abs_add_le (lvvv*rv + 2*lvv*rvv) (lv*rvvv),
        abs_add_le (lvvv*rv) (2*lvv*rvv)]
    _ = |lvvv| * |rv| + 2* |lvv| * |rvv| + |lv| * |rvvv| + |rvv| * |pv|^2 +
        4* |rv| * |pv| * |pvv| + 2* |r| * |pvv|^2 + 2* |r| * |pv| * |pvvv| := by
      simp only [abs_mul, abs_pow, abs_of_pos (by norm_num : (0:ℝ)<2),
        abs_of_pos (by norm_num : (0:ℝ)<4)]
    _ ≤ (C*W3)*(C*H1) + 2*(C*W2)*(C*H2) + (C*W1)*(C*H3) +
        (C*H2)*(C*P1)^2 + 4*(C*H1)*(C*P1)*(C*P2) +
        2*(C*X)*(C*P2)^2 + 2*(C*X)*(C*P1)*(C*P3) := by gcongr
    _ = C^2 * (W3*H1 + 2*W2*H2 + W1*H3) +
        C^3 * (H2*P1^2 + 4*H1*P1*P2 + 2*X*P2^2 + 2*X*P1*P3) := by ring
    _ ≤ C^3 * (W3*H1 + 2*W2*H2 + W1*H3) +
        C^3 * (H2*P1^2 + 4*H1*P1*P2 + 2*X*P2^2 + 2*X*P1*P3) := by gcongr
    _ = _ := by ring

end CriticalCollapse.RiiOwnerC
