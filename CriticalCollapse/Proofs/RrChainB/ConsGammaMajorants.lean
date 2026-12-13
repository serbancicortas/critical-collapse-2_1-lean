module

public import CriticalCollapse.Proofs.RrChainB.BondiDifferences

@[expose] public section
namespace CriticalCollapse.RrChainB

/-- RR-63-DC2-CONS, review C-1: all five products in the second
Bondi gamma difference are controlled by the E2 weight. -/
theorem rr63Dc2Cons_gammaSecondMajorants
    {r V X s Q Q₄ j eps B W f₁ f₂ fe₁ d₁ d₂ p₁ p₂ b : ℝ}
    (hr : 0 ≤ r) (hV : 0 < V) (hX : 0 ≤ X) (hs : 0 ≤ s) (hQ : 0 ≤ Q)
    (hQQ : Q ≤ Q₄) (hQ₂ : Q^2 ≤ Q₄)
    (hj : 1 ≤ j) (he : 0 ≤ eps) (hB : 0 ≤ B) (hW : 0 ≤ W)
    (hrW : r^2*s ≤ W) (hrX : r*X*s ≤ W/V)
    (hf₁ : |f₁| ≤ B*s/V) (hfe₁ : |fe₁| ≤ B*s/V*Q)
    (hf₂ : |f₂| ≤ B*s/V^2)
    (hd₁ : |d₁| ≤ B*eps*s/V*Q₄) (hd₂ : |d₂| ≤ B*eps*j^3*s/V^2*Q₄)
    (hp₁ : |p₁| ≤ B*eps*r^2*s*Q)
    (hp₂ : |p₂| ≤ B*eps*j*r*X*s*Q) (hb : |b| ≤ B*r*X*s) :
    16*|d₂|+128*|f₂| *|p₁|+64*|p₂| *|fe₁|+64*|b| *|d₁|+
        768*|b| *|f₁| *|p₁| ≤
      (16*B+256*B^2*W+768*B^3*W^2)*(eps*j^3*s/V^2*Q₄) := by
  let T := eps*j^3*s/V^2*Q₄
  let T₀ := eps*s/V^2*Q₄
  have hj0 := zero_le_one.trans hj
  have hQ₄ := hQ.trans hQQ
  have hjj : j ≤ j^3 := by
    calc j = j*1^2 := by ring
         _ ≤ j*j^2 := by gcongr
         _ = _ := by ring
  have hT₀ : 0 ≤ T₀ := by dsimp [T₀]; positivity
  have hTj : T₀*j ≤ T := by
    rw [show T = T₀*j^3 by dsimp [T,T₀]; ring]
    gcongr
  have hT1 : T₀ ≤ T := (le_mul_of_one_le_right hT₀ hj).trans hTj
  have hp₁' : |p₁| ≤ B*eps*r^2*s*Q₄ :=
    hp₁.trans (mul_le_mul_of_nonneg_left hQQ (by positivity))
  have h₁ : |d₂| ≤ B*T := hd₂.trans_eq (by dsimp [T]; ring)
  have h₂ : |f₂| *|p₁| ≤ B^2*W*T := by
    calc
      _ ≤ (B*s/V^2)*(B*eps*r^2*s*Q₄) := by gcongr
      _ = B^2*(r^2*s)*T₀ := by dsimp [T₀]; ring
      _ ≤ _ := by gcongr
  have h₃ : |p₂| *|fe₁| ≤ B^2*W*T := by
    calc
      _ ≤ (B*eps*j*(r*X*s)*Q)*(B*s/V*Q) :=
        mul_le_mul (hp₂.trans_eq (by ring)) hfe₁ (abs_nonneg _) (by positivity)
      _ ≤ (B*eps*j*(W/V)*Q)*(B*s/V*Q) := by gcongr
      _ = B^2*W*j*(eps*s/V^2)*Q^2 := by ring
      _ ≤ B^2*W*j*(eps*s/V^2)*Q₄ := by gcongr
      _ = B^2*W*(T₀*j) := by dsimp [T₀]; ring
      _ ≤ _ := by gcongr
  have h₄ : |b| *|d₁| ≤ B^2*W*T := by
    calc
      _ ≤ (B*(r*X*s))*(B*eps*s/V*Q₄) := by
        exact mul_le_mul (hb.trans_eq (by ring)) hd₁ (abs_nonneg _) (by positivity)
      _ ≤ (B*(W/V))*(B*eps*s/V*Q₄) := by gcongr
      _ = B^2*W*T₀ := by dsimp [T₀]; field_simp <;> ring
      _ ≤ _ := by gcongr
  have h₅ : |b| *|f₁| *|p₁| ≤ B^3*W^2*T := by
    calc
      _ ≤ (B*(r*X*s))*(B*s/V)*(B*eps*r^2*s*Q₄) := by
        have H : |b| ≤ B*(r*X*s) := hb.trans_eq (by ring)
        gcongr
      _ ≤ (B*(W/V))*(B*s/V)*(B*eps*(r^2*s)*Q₄) := by
        calc _ ≤ (B*(W/V))*(B*s/V)*(B*eps*r^2*s*Q₄) := by gcongr
             _ = _ := by ring
      _ = B^3*W*(r^2*s)*T₀ := by dsimp [T₀]; field_simp <;> ring
      _ ≤ B^3*W*W*T := by gcongr
      _ = _ := by ring
  change _ ≤ _ * T
  nlinarith only [h₁,h₂,h₃,h₄,h₅]

end CriticalCollapse.RrChainB
