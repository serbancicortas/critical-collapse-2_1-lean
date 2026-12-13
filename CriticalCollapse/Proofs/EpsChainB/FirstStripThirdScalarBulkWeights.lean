module

public import Mathlib

@[expose] public section

namespace CriticalCollapse.EpsChainB

/-- RR-64-B2, RR-64-B-C23 §5.2. In the normalized scalar source
weights, the cubic and the mixed products reduce to the same three
monomials. Here x is the pure incoming weight, y and z are the two
outgoing scalar weights, and Q is the matching-endpoint weight. -/
theorem firstStrip_thirdScalarBulkProducts {x y z Q k : ℝ}
    (hx : 0 ≤ x) (hx₁ : x ≤ 1) (hy : 0 ≤ y) (hyz : y ≤ z)
    (hzQ : z ≤ Q) (hyk : y ≤ k) (hk : 1 ≤ k) :
    let E := x^3+x*Q+y*z
    (x+y)^3 ≤ 4*k*E ∧
      (x+y)*(x^2+x*Q+z) ≤ (3+k)*E := by
  intro E
  have hz := hy.trans hyz
  have hQ := hz.trans hzQ
  have hk₀ : 0 ≤ k := by linarith
  have hxy : 0 ≤ x+y := by positivity
  have hCube : (x+y)^3 ≤ 4*(x^3+y^3) := by
    have H := mul_nonneg hxy (sq_nonneg (x-y))
    nlinarith only [H]
  have hY : y^3 ≤ k*(y*z) := by
    calc
      _ = y*(y*y) := by ring
      _ ≤ k*(y*z) := mul_le_mul hyk (mul_le_mul_of_nonneg_left hyz hy)
        (by positivity) hk₀
  have hPure : x^3 ≤ k*x^3 := le_mul_of_one_le_left (by positivity) hk
  have hMixed : x*Q ≥ 0 := by positivity
  constructor
  · apply hCube.trans
    change _ ≤ 4*k*(x^3+x*Q+y*z)
    nlinarith only [hY,hPure,mul_nonneg hk₀ hMixed]
  · have h₁ : x^2*Q ≤ x*Q :=
      mul_le_mul_of_nonneg_right (by nlinarith only [mul_nonneg hx (sub_nonneg.2 hx₁)]) hQ
    have h₂ : x*z ≤ x*Q := mul_le_mul_of_nonneg_left hzQ hx
    have h₃ : y*x^2 ≤ x*Q := by
      calc
        _ ≤ Q*x^2 := mul_le_mul_of_nonneg_right (hyz.trans hzQ) (sq_nonneg _)
        _ = x^2*Q := mul_comm _ _
        _ ≤ _ := h₁
    have h₄ : y*(x*Q) ≤ k*(x*Q) := mul_le_mul_of_nonneg_right hyk hMixed
    change _ ≤ (3+k)*(x^3+x*Q+y*z)
    have hRest : 0 ≤ (2+k)*(x^3+y*z) := by positivity
    nlinarith only [h₁,h₂,h₃,h₄,hRest]

/-- RR-64-B2, RR-64-B-C23 §5.2. These are the normalized
weights used in the estimate of the twice differentiated scalar source.
The square of the first outgoing weight is controlled by the matching
power even when the perturbed index lies below four. -/
theorem firstStrip_thirdScalarNormalizedWeights {X W T a m K : ℝ}
    (hX : 0 < X) (hX₁ : X ≤ 1) (hW : 0 < W) (hW₁ : W ≤ 1)
    (hT : 0 < T) (hTX : T ≤ X) (ha : 0 ≤ a) (hm : 2 ≤ m)
    (hCurve : W^m*T^(-1:ℝ) ≤ K) :
    let x := X^(a+1)
    let y := W^(m-1)*X^(-(1/2):ℝ)
    let z := W^(m-2)*X^(-(1/2):ℝ)
    let Q := W^(m-2)*T^(-(1/2):ℝ)
    x ≤ 1 ∧ y ≤ z ∧ z ≤ Q ∧ y ≤ Real.sqrt K ∧
      W^(m-1)*T^(-(1/2):ℝ) ≤ Q ∧
      W^(m-1) ≤ y ∧ W^(m-2) ≤ z := by
  intro x y z Q
  have hP : W^(m-1) ≤ W^(m-2) :=
    Real.rpow_le_rpow_of_exponent_ge hW hW₁ (by linarith)
  have hInv := Real.rpow_le_rpow_of_nonpos hT hTX (show -(1/2:ℝ) ≤ 0 by norm_num)
  have hOne : 1 ≤ X^(-(1/2):ℝ) := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hX hX₁
      (show -(1/2:ℝ) ≤ 0 by norm_num)
  have hY₂ : y^2 ≤ K := by
    calc
      _ = W^(2*m-2)*X^(-1:ℝ) := by
        dsimp [y]
        rw [pow_two,mul_mul_mul_comm,← Real.rpow_add hW,← Real.rpow_add hX]
        ring_nf
      _ ≤ W^m*T^(-1:ℝ) := mul_le_mul
        (Real.rpow_le_rpow_of_exponent_ge hW hW₁ (by linarith))
        (Real.rpow_le_rpow_of_nonpos hT hTX (by norm_num)) (by positivity) (by positivity)
      _ ≤ _ := hCurve
  exact ⟨Real.rpow_le_one hX.le hX₁ (by linarith),
    mul_le_mul_of_nonneg_right hP (by positivity),
    mul_le_mul_of_nonneg_left hInv (by positivity),
    Real.le_sqrt_of_sq_le hY₂,
    mul_le_mul_of_nonneg_right hP (by positivity),
    le_mul_of_one_le_right (by positivity) hOne,
    le_mul_of_one_le_right (by positivity) hOne⟩

end CriticalCollapse.EpsChainB
