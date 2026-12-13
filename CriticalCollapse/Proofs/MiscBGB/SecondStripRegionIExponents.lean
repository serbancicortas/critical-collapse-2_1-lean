module

public import CriticalCollapse.Proofs.MiscBGB.MonomialBounds

@[expose] public section
namespace CriticalCollapse.MiscBGB

/-- S2-K20 exponent conversion (BDFAM-CLOSE section 2.6): the outgoing
width converts the power-chart Region I estimates into the same six
uniform powers as on Region II. The coefficient is fixed before the
slice and all jets. -/
theorem secondStrip_regionI_chart_weights {n : ℕ} (hn : 4 ≤ n)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 1 ≤ B) :
    let a : ℝ := 1 - 1/(2*(n:ℝ))
    let θ := (a+2)/(2*(n:ℝ))
    let C := A * B^(2*(n:ℝ))
    ∀ {U V r₁ r₂ r₃ φ₁ φ₂ φ₃ : ℝ}, 0 < U → U ≤ 1 → |V| ≤ B * U^θ →
      |r₁| ≤ A * |V|^(2*(n:ℝ)-1) →
      |r₂| ≤ A * |V|^(2*(n:ℝ)-2) →
      |r₃| ≤ A * |V|^(2*(n:ℝ)-3) →
      |φ₁| ≤ (A * U^(-1/2:ℝ)) * |V|^((n:ℝ)-1) →
      |φ₂| ≤ (A * U^(-1/2:ℝ)) * |V|^((n:ℝ)-2) →
      |φ₃| ≤ (A * U^(-1/2:ℝ)) * |V|^((n:ℝ)-3) →
      |r₁| ≤ C * U^(161/64:ℝ) ∧
      |r₂| ≤ C * U^(69/32:ℝ) ∧
      |r₃| ≤ C * U^(115/64:ℝ) ∧
      |φ₁| ≤ C * U^(37/64:ℝ) ∧
      |φ₂| ≤ C * U^(7/32:ℝ) ∧
      |φ₃| ≤ C * U^(-9/64:ℝ) := by
  intro a θ C U V r₁ r₂ r₃ φ₁ φ₂ φ₃ hU hU1 hwidth h₁ h₂ h₃ h₄ h₅ h₆
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨_,_,_,_,hm₁,hm₂,hm₃,hm₄,hm₅,hm₆,_,_⟩ := strip_exponent_margins hn
  change _ ≤ ((n:ℝ)-1)*θ at hm₁
  change _ ≤ ((n:ℝ)-2)*θ at hm₂
  change _ ≤ ((n:ℝ)-3)*θ at hm₃
  change _ ≤ (2*(n:ℝ)-1)*θ at hm₄
  change _ ≤ (2*(n:ℝ)-2)*θ at hm₅
  change _ ≤ (2*(n:ℝ)-3)*θ at hm₆
  have scale {b d k x : ℝ} (hb : 0 ≤ b) (hbn : b ≤ 2*(n:ℝ))
      (hk : k ≤ d + θ*b) (hx : |x| ≤ A * (U^d * |V|^b)) :
      |x| ≤ C * U^k := by
    apply hx.trans
    calc
      A * (U^d * |V|^b) ≤ A * (B^b * U^k) :=
        mul_le_mul_of_nonneg_left (strip_monomial_bound hU hU1 (by linarith) hwidth hb hk) hA
      _ ≤ C * U^k := by
        have hh := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hB hbn) hA)
          (Real.rpow_nonneg hU.le k)
        simpa only [mul_assoc, C] using hh
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · apply scale (b := 2*(n:ℝ)-1) (d := 0) (by linarith) (by linarith) (by linarith only [hm₄])
    simpa only [Real.rpow_zero,one_mul] using h₁
  · apply scale (b := 2*(n:ℝ)-2) (d := 0) (by linarith) (by linarith) (by linarith only [hm₅])
    simpa only [Real.rpow_zero,one_mul] using h₂
  · apply scale (b := 2*(n:ℝ)-3) (d := 0) (by linarith) (by linarith) (by linarith only [hm₆])
    simpa only [Real.rpow_zero,one_mul] using h₃
  · exact scale (b := (n:ℝ)-1) (d := -1/2) (by linarith) (by linarith) (by linarith only [hm₁]) (by simpa only [mul_assoc] using h₄)
  · exact scale (b := (n:ℝ)-2) (d := -1/2) (by linarith) (by linarith) (by linarith only [hm₂]) (by simpa only [mul_assoc] using h₅)
  · exact scale (b := (n:ℝ)-3) (d := -1/2) (by linarith) (by linarith) (by linarith only [hm₃]) (by simpa only [mul_assoc] using h₆)

end CriticalCollapse.MiscBGB
