module

public import CriticalCollapse.Proofs.Ria279.C3PhiWeightedThirdFive

@[expose] public section
namespace CriticalCollapse.Prio7
open Set DoubleNull Ria279

/-- R63B-2, T2-8 (RR-63B-STEPS §2). The third weighted outgoing
jet has the T2-8 majorant when the physical scalar and radius jets
have the Region I weights. The two scalar value weights control
different terms in the third product derivative. -/
theorem r63b2_weightedThirdConeProduct {D : Set (ℝ × ℝ)} {r f : ℝ × ℝ → ℝ}
    {p : ℝ × ℝ} {U V X Z C : ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 3 r D) (hf : ContDiffOn ℝ 3 f D)
    (hp : p ∈ D) (hR : 0 < r p) (hU : 0 ≤ U) (hV : 0 < V) (hVU : V ≤ U)
    (hX : 0 ≤ X) (hZ : 0 ≤ Z) (hC : 0 ≤ C)
    (hZT : Z ≤ X/V) (hSmall : (r p)^2*X ≤ 1) (hSmall₂ : r p*U*Z*V ≤ 1)
    (hf₀ : |f p| ≤ C*min ((r p)^3*Z) ((r p)^2*Z*V))
    (hfV : |partialV D f p| ≤ C*(r p)^2*Z)
    (hfVV : |partialV D (partialV D f) p| ≤ C*r p*X/V)
    (hfVVV : |partialV D (partialV D (partialV D f)) p| ≤ C*X*U/V^2)
    (hRV : |partialV D r p| ≤ 1)
    (hRVV : |partialV D (partialV D r) p| ≤ C*r p*X*U/V)
    (hRVVV : |partialV D (partialV D (partialV D r)) p| ≤ C*X*(U/V)^2) :
    |partialV D (partialV D (partialV D (fun q => Real.sqrt (r q)*f q))) p| ≤
      (4*C+3*C^2)*Real.sqrt (r p)*X*U/V^2 := by
  let R := r p
  let S := Real.sqrt R
  let T := X*U/V^2
  let a := partialV D r p
  let b := partialV D (partialV D r) p
  let d := partialV D (partialV D (partialV D r)) p
  let f₁ := partialV D f p
  let f₂ := partialV D (partialV D f) p
  let f₃ := partialV D (partialV D (partialV D f)) p
  have hS : 0 < S := Real.sqrt_pos.mpr hR
  have hS₂ : S^2 = R := Real.sq_sqrt hR.le
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hXT : X/V ≤ T := by
    dsimp only [T]
    apply (le_div_iff₀ (sq_pos_of_pos hV)).2
    calc
      X/V*V^2 = X*V := by field_simp
      _ ≤ X*U := mul_le_mul_of_nonneg_left hVU hX
  have hZ' := hZT.trans hXT
  have hF₁ := hf₀.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hC)
  have hF₂ := hf₀.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hC)
  change |a| ≤ 1 at hRV
  change |b| ≤ C*R*X*U/V at hRVV
  change |d| ≤ C*X*(U/V)^2 at hRVVV
  change |f₁| ≤ C*R^2*Z at hfV
  change |f₂| ≤ C*R*X/V at hfVV
  have hfVVV' : |f₃| ≤ C*T := hfVVV.trans_eq (by dsimp only [T]; ring)
  have h₁ : |S*f₃| ≤ C*S*T := by
    rw [abs_mul,abs_of_pos hS]
    exact (mul_le_mul_of_nonneg_left hfVVV' hS.le).trans_eq (by ring)
  have h₂ : |a*f₂/S| ≤ C*S*T := by
    rw [abs_div,abs_mul,abs_of_pos hS]
    calc
      _ ≤ 1*(C*R*X/V)/S := by gcongr
      _ = C*S*(X/V) := by rw [← hS₂]; field_simp
      _ ≤ C*S*T := by gcongr
  have h₃ : |b*f₁/S| ≤ C^2*S*T := by
    rw [abs_div,abs_mul,abs_of_pos hS]
    calc
      _ ≤ (C*R*X*U/V)*(C*R^2*Z)/S := by gcongr
      _ ≤ (C*R*X*U/V)*(C*R^2*(X/V))/S := by gcongr
      _ = (C^2*S*T)*(R^2*X) := by rw [← hS₂]; dsimp only [T]; field_simp <;> ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hSmall
  have h₄ : |a^2*f₁/S^3| ≤ C*S*T := by
    rw [abs_div,abs_mul,abs_pow,abs_pow,abs_of_pos hS]
    calc
      _ ≤ 1^2*(C*R^2*Z)/S^3 := by gcongr
      _ = C*S*Z := by rw [← hS₂]; field_simp
      _ ≤ C*S*T := by gcongr
  have h₅ : |f p*d/S| ≤ C^2*S*T := by
    rw [abs_div,abs_mul,abs_of_pos hS]
    change |f p| ≤ C*(R^2*Z*V) at hF₂
    calc
      _ ≤ (C*(R^2*Z*V))*(C*X*(U/V)^2)/S := by gcongr
      _ = (C^2*S*T)*(R*U*Z*V) := by rw [← hS₂]; dsimp only [T]; field_simp <;> ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hSmall₂
  have h₆ : |f p*a*b/S^3| ≤ C^2*S*T := by
    rw [abs_div,abs_mul,abs_mul,abs_pow,abs_of_pos hS]
    change |f p| ≤ C*(R^3*Z) at hF₁
    calc
      _ ≤ (C*(R^3*Z))*1*(C*R*X*U/V)/S^3 := by gcongr
      _ ≤ (C*(R^3*(X/V)))*1*(C*R*X*U/V)/S^3 := by gcongr
      _ = (C^2*S*T)*(R^2*X) := by rw [← hS₂]; dsimp only [T]; field_simp <;> ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hSmall
  have h₇ : |f p*a^3/S^5| ≤ C*S*T := by
    rw [abs_div,abs_mul,abs_pow,abs_pow,abs_of_pos hS]
    calc
      _ ≤ (C*(R^3*Z))*1^3/S^5 := by gcongr
      _ = C*S*Z := by rw [← hS₂]; field_simp
      _ ≤ C*S*T := by gcongr
  have hEq := sqrtProduct_thirdV5 hD hr hf hp hR
  change _ = S*f₃+(3*a/(2*S))*f₂+
    3*(b/(2*S)-a^2/(4*S^3))*f₁+
    f p*(d/(2*S)-3*a*b/(4*S^3)+3*a^3/(8*S^5)) at hEq
  rw [hEq,show S*f₃+(3*a/(2*S))*f₂+3*(b/(2*S)-a^2/(4*S^3))*f₁+
    f p*(d/(2*S)-3*a*b/(4*S^3)+3*a^3/(8*S^5)) =
    S*f₃+(3/2)*(a*f₂/S)+(3/2)*(b*f₁/S)-(3/4)*(a^2*f₁/S^3)+
    (1/2)*(f p*d/S)-(3/4)*(f p*a*b/S^3)+(3/8)*(f p*a^3/S^5) by ring]
  have e₁ := abs_add_le (S*f₃) ((3/2)*(a*f₂/S))
  have e₂ := abs_add_le (S*f₃+(3/2)*(a*f₂/S)) ((3/2)*(b*f₁/S))
  have e₃ := abs_sub (S*f₃+(3/2)*(a*f₂/S)+(3/2)*(b*f₁/S)) ((3/4)*(a^2*f₁/S^3))
  have e₄ := abs_add_le (S*f₃+(3/2)*(a*f₂/S)+(3/2)*(b*f₁/S)-(3/4)*(a^2*f₁/S^3))
    ((1/2)*(f p*d/S))
  have e₅ := abs_sub (S*f₃+(3/2)*(a*f₂/S)+(3/2)*(b*f₁/S)-(3/4)*(a^2*f₁/S^3)+(1/2)*(f p*d/S))
    ((3/4)*(f p*a*b/S^3))
  have e₆ := abs_add_le (S*f₃+(3/2)*(a*f₂/S)+(3/2)*(b*f₁/S)-(3/4)*(a^2*f₁/S^3)+
    (1/2)*(f p*d/S)-(3/4)*(f p*a*b/S^3)) ((3/8)*(f p*a^3/S^5))
  norm_num only [abs_mul,abs_div] at e₁ e₂ e₃ e₄ e₅ e₆ h₁ h₂ h₃ h₄ h₅ h₆ h₇
  have hCT : 0 ≤ C*S*T := by positivity
  have hCT₂ : 0 ≤ C^2*S*T := by positivity
  calc
    _ ≤ (4*C+3*C^2)*S*T := by
      linarith only [e₁,e₂,e₃,e₄,e₅,e₆,h₁,h₂,h₃,h₄,h₅,h₆,h₇,hCT,hCT₂]
    _ = _ := by dsimp [T,S,R]; ring

end CriticalCollapse.Prio7
