module

public import CriticalCollapse.Proofs.RrChainB.CurveHigherWeights

@[expose] public section
namespace CriticalCollapse.RrChainB

/-- RR-64-A (C4), RR-64A-CLOSE §2.3. The physical outgoing scalar
error weights give the three chart remainder weights after
multiplication by the actual square root of the radius. -/
theorem rr64A_curveScalarErrorChartJets {N B K₀ : ℝ}
    (hN : 1 ≤ N) (hB : 0 ≤ B) (hK₀ : 0 < K₀) :
    ∃ C > 0, ∀ {m : ℝ}, 1 ≤ m → m ≤ N → ∀ {X Y W k x r f₁ f₂ f₃ : ℝ},
      0 < X → 0 < Y → 0 < W → K₀ ≤ k → 3/4 ≤ x → x ≤ 1 →
      0 ≤ r → r ≤ B*X → Y = k*X^(x+2) → Y = W^(2*m) →
      |f₁| ≤ B*X^(x+1)*Y^(-x) →
      |f₂| ≤ B*X^(x+1)*Y^(-x-1) →
      |f₃| ≤ B*X^(x+1)*Y^(-x-2) →
      let j₁ := 2*m*W^(2*m-1)
      let j₂ := -(2*m)*(2*m-1)*W^(2*m-2)
      let j₃ := 2*m*(2*m-1)*(2*m-2)*W^(2*m-3)
      let μ := 5/2-x/2-x^2
      Real.sqrt r*|j₁*f₁| ≤ C*W^(m-1)*X^μ ∧
      Real.sqrt r*|j₂*f₁+j₁^2*f₂| ≤ C*W^(m-2)*X^μ ∧
      Real.sqrt r*|j₃*f₁+3*j₁*j₂*f₂+j₁^3*f₃| ≤ C*W^(m-3)*X^μ := by
  let k₀ := min 1 K₀
  let T := 2*N
  let A := B*k₀^(-(1/2):ℝ)
  let C := (1+T+2*T^2+5*T^3)*(1+Real.sqrt B*A)
  have hk₀ : 0 < k₀ := lt_min one_pos hK₀
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hT : 0 < T := by dsimp [T]; linarith only [hN]
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro m hm hmN X Y W k x r f₁ f₂ f₃ hX hY hW hk hx hx1 hr hrB hCurve hChart h₁ h₂ h₃ j₁ j₂ j₃ μ
  have hkPos : 0 < k := hK₀.trans_le hk
  have hCoeff : k^(1/2-x) ≤ k₀^(-(1/2):ℝ) := calc
    _ ≤ k₀^(1/2-x) := Real.rpow_le_rpow_of_nonpos hk₀ ((min_le_right _ _).trans hk)
      (by linarith only [hx])
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hk₀ (min_le_left _ _) (by linarith only [hx1])
  have hNormalize {f j : ℝ} (hf : |f| ≤ B*X^(x+1)*Y^(1-x-j)) :
      |f| ≤ (A*X^(μ-1/2))*W^(m-2*m*j) := by
    have hPower : X^(x+1)*Y^(1/2-x) = k^(1/2-x)*X^(μ-1/2) := by
      rw [hCurve,Real.mul_rpow hkPos.le (Real.rpow_nonneg hX.le _),
        ← Real.rpow_mul hX.le, mul_left_comm,← Real.rpow_add hX]
      rw [show x+1+(x+2)*(1/2-x) = μ-1/2 by dsimp only [μ]; ring]
    have hChartPower : Y^(1/2-j) = W^(m-2*m*j) := by
      rw [hChart,← Real.rpow_mul hW.le,show 2*m*(1/2-j) = m-2*m*j by ring]
    calc
      _ ≤ B*X^(x+1)*Y^(1-x-j) := hf
      _ = (B*(X^(x+1)*Y^(1/2-x)))*Y^(1/2-j) := by
        rw [show 1-x-j = (1/2-x)+(1/2-j) by ring,Real.rpow_add hY]
        ring
      _ = (B*k^(1/2-x))*X^(μ-1/2)*W^(m-2*m*j) := by rw [hPower,hChartPower]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCoeff hB) (by positivity))
        (by positivity)
  have H₁ := hNormalize (j := 1) (by simpa only [show 1-x-1 = -x by ring] using h₁)
  have H₂ := hNormalize (j := 2) (by simpa only [show 1-x-2 = -x-1 by ring] using h₂)
  have H₃ := hNormalize (j := 3) (by simpa only [show 1-x-3 = -x-2 by ring] using h₃)
  rw [mul_one] at H₁
  rw [show 2*m*2 = 4*m by ring] at H₂
  rw [show 2*m*3 = 6*m by ring] at H₃
  obtain ⟨H₁,H₂,H₃⟩ := rr64A_curvePowerJetWeights hm hmN hW H₁ H₂ H₃
  have hT₁ : T ≤ 1+T+2*T^2+5*T^3 := by nlinarith only [show 0 ≤ T^3 by positivity, sq_nonneg T]
  have hT₂ : 2*T^2 ≤ 1+T+2*T^2+5*T^3 := by linarith only [show 0 ≤ T^3 by positivity,hT]
  have hT₃ : 5*T^3 ≤ 1+T+2*T^2+5*T^3 := by nlinarith only [hT,sq_nonneg T]
  have hFinish {f t j : ℝ} (ht : 0 ≤ t) (hT' : t ≤ 1+T+2*T^2+5*T^3)
      (hf : |f| ≤ t*(A*X^(μ-1/2))*W^(m-j)) :
      Real.sqrt r*|f| ≤ C*W^(m-j)*X^μ := by
    have hS : Real.sqrt r ≤ Real.sqrt B*X^(1/2:ℝ) := by
      rw [← Real.sqrt_eq_rpow,← Real.sqrt_mul hB]
      exact Real.sqrt_le_sqrt hrB
    calc
      _ ≤ (Real.sqrt B*X^(1/2:ℝ))*(t*(A*X^(μ-1/2))*W^(m-j)) :=
        mul_le_mul hS hf (abs_nonneg _) (by positivity)
      _ = t*(Real.sqrt B*A)*W^(m-j)*X^μ := by
        rw [show (Real.sqrt B*X^(1/2:ℝ))*(t*(A*X^(μ-1/2))*W^(m-j)) =
          t*(Real.sqrt B*A)*W^(m-j)*(X^(1/2:ℝ)*X^(μ-1/2)) by ring,
          ← Real.rpow_add hX,show 1/2+(μ-1/2) = μ by ring]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul hT' (by linarith) (by positivity) (by positivity)
  exact ⟨hFinish hT.le hT₁ H₁,hFinish (by positivity) hT₂ H₂,hFinish (by positivity) hT₃ H₃⟩

end CriticalCollapse.RrChainB
