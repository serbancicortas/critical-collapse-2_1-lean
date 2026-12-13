module

public import CriticalCollapse.Proofs.FrontierW74.C23Fibre
public import CriticalCollapse.Proofs.RrChainC.FirstStripC23Exponents

@[expose] public section

namespace CriticalCollapse.FrontierW74

/-- Graph node RR-64-B2-SIDES (RR-64-B-C23 §3.1). Either power-chart
label can be used to majorize any nonnegative outgoing exponent through
`2*n`, with a single coefficient for the entire real-index window. -/
theorem rr64b2Sides_compareLabelPowers {n W Y : ℝ}
    (hW : 0 ≤ W) (hY : 0 ≤ Y) (h₁ : W ≤ 2*Y) (h₂ : Y ≤ 2*W) :
    ∀ e : ℝ, 0 ≤ e → e ≤ 2*n →
      W^e ≤ (2:ℝ)^(2*n)*Y^e ∧ Y^e ≤ (2:ℝ)^(2*n)*W^e := by
  intro e he heN
  have h : (2:ℝ)^e ≤ (2:ℝ)^(2*n) := Real.rpow_le_rpow_of_exponent_le (by norm_num) heN
  have compare {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ≤ 2*y) :
      x^e ≤ (2:ℝ)^(2*n)*y^e := by
    calc
      _ ≤ (2*y)^e := Real.rpow_le_rpow hx hxy he
      _ = (2:ℝ)^e*y^e := Real.mul_rpow (by norm_num) hy
      _ ≤ _ := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hy _)
  exact ⟨compare hW hY h₁,compare hY hW h₂⟩

/-- Graph node RR-64-B2-SIDES (RR-64-B-C23 §3.1 and §5.3). A
uniform comparison of the matching time and original power label gives
all three weight inequalities used by the third-lapse cancellation. -/
theorem rr64b2Sides_signedTraceWeights {m n T W C : ℝ}
    (hm : (199/50:ℝ) ≤ m) (hmn : m ≤ n) (hC : 1 ≤ C)
    (hT : 0 < T) (hT₁ : T ≤ 1) (hW : 0 < W) (hW₁ : W ≤ 1) :
    let β := (6*m-1)/(4*m^2)
    W ≤ C*T^β → T^β ≤ C*W →
    W^m ≤ (C+C^n)*T ∧ W^(m-1) ≤ (C+C^n)*T ∧ T^β ≤ (C+C^n)*W := by
  intro β hUp hLo
  have h₁ := rr64b2Sides_matchingPowerForLapse hm hmn hC hT hT₁ hW hUp
  have hC₀ := zero_le_one.trans hC
  have hPow : 0 ≤ C^n := Real.rpow_nonneg hC₀ _
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₀) hT.le)
  exact ⟨(Real.rpow_le_rpow_of_exponent_ge hW hW₁ (by linarith : m-1 ≤ m)).trans h₂,
    h₂,hLo.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hPow) hW.le)⟩

end CriticalCollapse.FrontierW74
