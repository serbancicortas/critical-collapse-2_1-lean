module

public import CriticalCollapse.Proofs.RrChainB.CurveHigherWeights

@[expose] public section
namespace CriticalCollapse.RrChainB

/-- RR-64-A (C2), RR-64A-CLOSE §2.3. The Region I radius weights
at the matching monomial give all three power-chart weights, with
the relative first-jet error kept at its original order. -/
theorem rr64A_curveRadiusChartWeights {m N B K₀ : ℝ}
    (hm : 1 ≤ m) (hmN : m ≤ N) (hB : 0 ≤ B) (hK₀ : 0 < K₀) :
    let M := B*(1+K₀⁻¹)
    let T := 2*N
    let C := 1+T*M+2*T^2*M+5*T^3*M
    ∀ {X Y W k x r s₁ s₂ s₃ : ℝ},
      0 < X → 0 < Y → Y ≤ 1 → 0 < W → K₀ ≤ k →
      0 ≤ x → x ≤ 1 → r ≤ X →
      Y = k*X^(x+2) → Y = W^(2*m) →
      |s₁| ≤ B →
      |s₁-1/2| ≤ B*X^(2-x*(x+1)) →
      |s₂| ≤ B*r*(X/Y)^(x+1) →
      |s₃| ≤ B*(X/Y)^(x+2) →
      let j₁ := 2*m*W^(2*m-1)
      let j₂ := -(2*m)*(2*m-1)*W^(2*m-2)
      let j₃ := 2*m*(2*m-1)*(2*m-2)*W^(2*m-3)
      |j₁*s₁| ≤ C*W^(2*m-1) ∧
      |j₂*s₁+j₁^2*s₂| ≤ C*W^(2*m-2) ∧
      |j₃*s₁+3*j₁*j₂*s₂+j₁^3*s₃| ≤ C*W^(2*m-3) ∧
      |j₁*s₁-m*W^(2*m-1)| ≤ C*W^(2*m-1)*X^(2-x*(x+1)) := by
  intro M T C
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hML : B ≤ M := le_mul_of_one_le_right hB
    (by linarith only [inv_nonneg.mpr hK₀.le])
  have hTR : 0 < T := by dsimp [T]; linarith only [hm,hmN]
  intro X Y W k x r s₁ s₂ s₃ hX hY hY1 hW hk hx hx1 hr hcurve hchart h₁ h₁rel h₂ h₃ j₁ j₂ j₃
  have hkPos := hK₀.trans_le hk
  have hScale {q : ℝ} : X^(x+2)*Y^q = k⁻¹*Y^(q+1) := by
    have hEq : k⁻¹*Y = X^(x+2) := by
      rw [hcurve,← mul_assoc,inv_mul_cancel₀ hkPos.ne',one_mul]
    rw [Real.rpow_add hY,Real.rpow_one,← hEq]
    ring
  have hCoeff : B*k⁻¹ ≤ M := calc
    _ ≤ B*K₀⁻¹ := mul_le_mul_of_nonneg_left (inv_anti₀ hK₀ hk) hB
    _ ≤ M := by dsimp only [M]; nlinarith only [hB]
  have h₂' : |s₂| ≤ M*Y^(-1:ℝ) := calc
    _ ≤ (B*X)*(X/Y)^(x+1) := h₂.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hr hB) (by positivity))
    _ = (B*k⁻¹)*Y^(-x) := by
      rw [Real.div_rpow hX.le hY.le,div_eq_mul_inv,← Real.rpow_neg hY.le]
      have hPower : X*X^(x+1) = X^(x+2) := calc
        _ = X^(1:ℝ)*X^(x+1) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hX,show 1+(x+1) = x+2 by ring]
      calc
        _ = B*((X*X^(x+1))*Y^(-(x+1))) := by ring
        _ = _ := by rw [hPower,hScale,show -(x+1)+1 = -x by ring]; ring
    _ ≤ M*Y^(-1:ℝ) := mul_le_mul hCoeff
      (Real.rpow_le_rpow_of_exponent_ge hY hY1 (neg_le_neg hx1)) (by positivity) hM
  have h₃' : |s₃| ≤ M*Y^(-2:ℝ) := calc
    _ ≤ B*(X/Y)^(x+2) := h₃
    _ = (B*k⁻¹)*Y^(-x-1) := by
      rw [Real.div_rpow hX.le hY.le,div_eq_mul_inv,← Real.rpow_neg hY.le,
        hScale,show -(x+2)+1 = -x-1 by ring]
      ring
    _ ≤ M*Y^(-2:ℝ) := mul_le_mul hCoeff
      (Real.rpow_le_rpow_of_exponent_ge hY hY1 (by linarith only [hx1])) (by positivity) hM
  rw [hchart,← Real.rpow_mul hW.le,show 2*m*(-1) = 2*m-4*m by ring] at h₂'
  rw [hchart,← Real.rpow_mul hW.le,show 2*m*(-2) = 2*m-6*m by ring] at h₃'
  have h₁' : |s₁| ≤ M*W^(2*m-2*m) := by simpa using h₁.trans hML
  obtain ⟨b₁,b₂,b₃⟩ := rr64A_curvePowerJetWeights hm hmN hW h₁' h₂' h₃'
  have hPos₁ : 0 ≤ T*M := by positivity
  have hPos₂ : 0 ≤ 2*T^2*M := by positivity
  have hPos₃ : 0 ≤ 5*T^3*M := by positivity
  have hC₁ : T*M ≤ C := by dsimp only [C]; linarith only [hPos₂,hPos₃]
  have hC₂ : 2*T^2*M ≤ C := by dsimp only [C]; linarith only [hPos₁,hPos₃]
  have hC₃ : 5*T^3*M ≤ C := by dsimp only [C]; linarith only [hPos₁,hPos₂]
  refine ⟨b₁.trans (mul_le_mul_of_nonneg_right hC₁ (by positivity)),
    b₂.trans (mul_le_mul_of_nonneg_right hC₂ (by positivity)),
    b₃.trans (mul_le_mul_of_nonneg_right hC₃ (by positivity)),?_⟩
  have hj : 0 ≤ j₁ := by
    dsimp only [j₁]
    exact mul_nonneg (by linarith only [hm]) (by positivity)
  rw [show j₁*s₁-m*W^(2*m-1) = j₁*(s₁-1/2) by dsimp only [j₁]; ring,
    abs_mul,abs_of_nonneg hj]
  calc
    _ ≤ j₁*(B*X^(2-x*(x+1))) := mul_le_mul_of_nonneg_left h₁rel hj
    _ = (2*m*B)*W^(2*m-1)*X^(2-x*(x+1)) := by dsimp only [j₁]; ring
    _ ≤ _ := by
      have hCoef : 2*m*B ≤ T*M :=
        mul_le_mul (by dsimp [T]; linarith only [hmN]) hML hB hTR.le
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hCoef.trans hC₁) (by positivity)) (by positivity)

end CriticalCollapse.RrChainB
