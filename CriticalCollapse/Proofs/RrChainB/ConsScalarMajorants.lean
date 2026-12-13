module

public import CriticalCollapse.Proofs.RrChainB.BondiDifferences

@[expose] public section
namespace CriticalCollapse.RrChainB

/-- RR-63-DC2-CONS §4.1: the five scalar conversion terms have the
sharp similarity weight. Here h is the inverse square root of X,
s = X^(c²), and Q is the admissible loss. -/
theorem rr63Dc2Cons_scalarSecondMajorants
    {r V X h s Q j eps B W f₁ f₂ fe₁ d₁ d₂ p₁ p₂ b : ℝ}
    (hr : 0 ≤ r) (hV : 0 < V) (hX : 1 ≤ X) (hh : 0 < h)
    (hXh : X*h^2 = 1) (hs : 0 ≤ s) (hQ : 0 ≤ Q) (hj : 1 ≤ j)
    (he : 0 ≤ eps) (hB : 0 ≤ B) (hW : 0 ≤ W)
    (hrV : r/V ≤ X) (hrW : r^2*s ≤ W)
    (hf₁ : |f₁| ≤ B/V*h) (hfe₁ : |fe₁| ≤ B/V*h)
    (hf₂ : |f₂| ≤ B*(V⁻¹^2*h+r/V*s))
    (hd₁ : |d₁| ≤ B*eps*j*r^2/V*s*h*Q)
    (hd₂ : |d₂| ≤ B*eps*j^2*r/V*s*Q)
    (hp₁ : |p₁| ≤ B*eps*r^2*s*Q)
    (hp₂ : |p₂| ≤ B*eps*j*r*X*s*Q) (hb : |b| ≤ B*r*X*s) :
    16*|d₂|+128*|f₂| *|p₁|+64*|p₂| *|fe₁|+64*|b| *|d₁|+
        768*|b| *|f₁| *|p₁| ≤
      (16*B+192*B^2+192*B^2*W+768*B^3*W)*(eps*j^2*r/V*s*Q/h) := by
  let T := eps*j^2*r/V*s*Q/h
  let T₀ := eps*r/V*s*Q/h
  have hj0 := zero_le_one.trans hj
  have hJ : j ≤ j^2 := by nlinarith only [mul_nonneg hj0 (sub_nonneg.mpr hj)]
  have hJ1 := hj.trans hJ
  have hT₀ : 0 ≤ T₀ := by dsimp [T₀]; positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hTj : T₀*j ≤ T := by
    rw [show T = T₀*j^2 by dsimp [T,T₀]; ring]
    gcongr
  have hT1 : T₀ ≤ T := (le_mul_of_one_le_right hT₀ hj).trans hTj
  have hXhh : X*h = h⁻¹ := by
    rw [← one_div]
    apply (eq_div_iff hh.ne').2
    nlinarith only [hXh]
  have hhalf : h ≤ 1 := by
    have H : h^2 ≤ 1 := by
      nlinarith only [hXh,mul_nonneg (sub_nonneg.mpr hX) (sq_nonneg h)]
    by_contra! H'
    nlinarith only [H,mul_pos (sub_pos.mpr H') (show 0 < h+1 by positivity)]
  have h1h : 1 ≤ h⁻¹ := (one_le_inv₀ hh).mpr hhalf
  have hterm1 : |d₂| ≤ B*T := by
    apply hd₂.trans
    calc
      _ ≤ (B*eps*j^2*r/V*s*Q)*h⁻¹ :=
        le_mul_of_one_le_right (show 0 ≤ B*eps*j^2*r/V*s*Q by positivity) h1h
      _ = _ := by dsimp [T]; ring
  have hterm2 : |f₂| *|p₁| ≤ B^2*(1+W)*T := by
    calc
      _ ≤ (B*(V⁻¹^2*h+r/V*s))*(B*eps*r^2*s*Q) :=
        mul_le_mul hf₂ hp₁ (abs_nonneg _) (by positivity)
      _ = B^2*((r/V)*h*h+(r^2*s)*h)*T₀ := by dsimp [T₀]; field_simp <;> ring
      _ ≤ B^2*(1+W)*T₀ := by
        have H₁ : (r/V)*h*h ≤ 1 := by
          calc _ ≤ X*h*h := by gcongr
               _ = 1 := by nlinarith only [hXh]
        have H₂ : (r^2*s)*h ≤ W :=
          (mul_le_of_le_one_right (by positivity) hhalf).trans hrW
        gcongr
      _ ≤ _ := by gcongr
  have hterm3 : |p₂| *|fe₁| ≤ B^2*T := by
    calc
      _ ≤ (B*eps*j*r*X*s*Q)*(B/V*h) :=
        mul_le_mul hp₂ hfe₁ (abs_nonneg _) (by positivity)
      _ = B^2*(T₀*j) := by
        dsimp [T₀]
        linear_combination (B^2*eps*j*r/V*s*Q)*hXhh
      _ ≤ _ := by gcongr
  have hterm4 : |b| *|d₁| ≤ B^2*W*T := by
    calc
      _ ≤ (B*r*X*s)*(B*eps*j*r^2/V*s*h*Q) :=
        mul_le_mul hb hd₁ (abs_nonneg _) (by positivity)
      _ = B^2*(r^2*s)*(T₀*j) := by
        dsimp [T₀]
        linear_combination (B^2*eps*j*r^3/V*s^2*Q)*hXhh
      _ ≤ _ := by gcongr
  have hterm5 : |b| *|f₁| *|p₁| ≤ B^3*W*T := by
    calc
      _ ≤ (B*r*X*s)*(B/V*h)*(B*eps*r^2*s*Q) := by
        gcongr
      _ = B^3*(r^2*s)*T₀ := by
        dsimp [T₀]
        linear_combination (B^3*eps*r^3/V*s^2*Q)*hXhh
      _ ≤ _ := by gcongr
  change _ ≤ _ * T
  nlinarith only [hterm1,hterm2,hterm3,hterm4,hterm5]

end CriticalCollapse.RrChainB
