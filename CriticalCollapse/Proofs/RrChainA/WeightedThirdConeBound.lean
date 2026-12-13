module

public import CriticalCollapse.Proofs.Ria279.C3PhiGWeightsFive

@[expose] public section
namespace CriticalCollapse.RrChainA
open Ria279

/-- R63B-4 K6b, Table T2-8 (RR-63B-STEPS L103–111).
Leibniz' rule with the two scalar minima gives the exact third
weighted cone bound, including the term with the third radius jet. -/
theorem r63b4_weightedThirdConeLeibniz {S U V X Z A J f f₁ f₂ f₃ rv rvv rvvv w : ℝ}
    (hS : 0 < S) (hU : 0 < U) (hV : 0 < V) (hVU : V ≤ U)
    (hSU : S^2 ≤ U) (hX : 0 ≤ X) (hZ : 0 ≤ Z) (hZT : Z ≤ X/V)
    (hsmall₁ : S^4*X ≤ 1) (hsmall₂ : S^2*U*Z*V ≤ 1) (hA : 0 ≤ A) (hJ : 0 ≤ J)
    (hf : |f| ≤ A*S^6*Z) (hf' : |f| ≤ A*S^4*Z*V) (hf₁ : |f₁| ≤ A*S^4*Z)
    (hf₂ : |f₂| ≤ A*S^2*X/V) (hf₃ : |f₃| ≤ A*X*U/V^2)
    (hrv : |rv| ≤ 1) (hrvv : |rvv| ≤ J*S^2*X*U/V) (hrvvv : |rvvv| ≤ J*X*(U/V)^2)
    (he : w = S*f₃+(3*rv/(2*S))*f₂+
      3*(rvv/(2*S)-rv^2/(4*S^3))*f₁+
      f*(rvvv/(2*S)-3*rv*rvv/(4*S^3)+3*rv^3/(8*S^5))) :
    |w| ≤ (5*A+3*A*J)*S*X*U/V^2 := by
  obtain ⟨hT,hZ',hSmall,_,_,_,_⟩ :=
    ribC3phi_PG2weights5 hS hU hV hVU hSU hX hZ hZT hsmall₁ hsmall₂
  let T := X*U/V^2
  have hT₀ : 0 ≤ T := by positivity
  have b₁ : |rv*f₂/S^2| ≤ A*T := by
    rw [abs_div,abs_mul,abs_pow,abs_of_pos hS]
    calc
      _ ≤ 1*(A*S^2*X/V)/S^2 := by gcongr
      _ = A*(X/V) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hT hA
  have b₂ : |rvv*f₁/S^2| ≤ A*J*T := by
    rw [abs_div,abs_mul,abs_pow,abs_of_pos hS]
    calc
      _ ≤ (J*S^2*X*U/V)*(A*S^4*Z)/S^2 := by gcongr
      _ = (A*J*T)*(S^4*Z*V) := by dsimp only [T]; field_simp
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hSmall
  have b₃ : |rv^2*f₁/S^4| ≤ A*T := by
    rw [abs_div,abs_mul,abs_pow,abs_pow,abs_of_pos hS]
    calc
      _ ≤ 1^2*(A*S^4*Z)/S^4 := by gcongr
      _ = A*Z := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hZ' hA
  have b₄ : |f*rvvv/S^2| ≤ A*J*T := by
    rw [abs_div,abs_mul,abs_pow,abs_of_pos hS]
    calc
      _ ≤ (A*S^4*Z*V)*(J*X*(U/V)^2)/S^2 := by gcongr
      _ = (A*J*T)*(S^2*U*Z*V) := by dsimp only [T]; field_simp
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hsmall₂
  have b₅ : |f*rv*rvv/S^4| ≤ A*J*T := by
    rw [abs_div,abs_mul,abs_mul,abs_pow,abs_of_pos hS]
    calc
      _ ≤ (A*S^6*Z)*1*(J*S^2*X*U/V)/S^4 := by gcongr
      _ = (A*J*T)*(S^4*Z*V) := by dsimp only [T]; field_simp
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hSmall
  have b₆ : |f*rv^3/S^6| ≤ A*T := by
    rw [abs_div,abs_mul,abs_pow,abs_pow,abs_of_pos hS]
    calc
      _ ≤ (A*S^6*Z)*1^3/S^6 := by gcongr
      _ = A*Z := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hZ' hA
  have he' : w/S = f₃+(3/2)*(rv*f₂/S^2)+(3/2)*(rvv*f₁/S^2)-
      (3/4)*(rv^2*f₁/S^4)+(1/2)*(f*rvvv/S^2)-(3/4)*(f*rv*rvv/S^4)+
      (3/8)*(f*rv^3/S^6) := by rw [he]; field_simp; ring
  have hBound : |w/S| ≤ (5*A+3*A*J)*T := by
    rw [he']
    have h₁ := abs_add_le f₃ ((3/2)*(rv*f₂/S^2))
    have h₂ := abs_add_le (f₃+(3/2)*(rv*f₂/S^2)) ((3/2)*(rvv*f₁/S^2))
    have h₃ := abs_sub (f₃+(3/2)*(rv*f₂/S^2)+(3/2)*(rvv*f₁/S^2)) ((3/4)*(rv^2*f₁/S^4))
    have h₄ := abs_add_le
      (f₃+(3/2)*(rv*f₂/S^2)+(3/2)*(rvv*f₁/S^2)-(3/4)*(rv^2*f₁/S^4))
      ((1/2)*(f*rvvv/S^2))
    have h₅ := abs_sub
      (f₃+(3/2)*(rv*f₂/S^2)+(3/2)*(rvv*f₁/S^2)-(3/4)*(rv^2*f₁/S^4)+(1/2)*(f*rvvv/S^2))
      ((3/4)*(f*rv*rvv/S^4))
    have h₆ := abs_add_le
      (f₃+(3/2)*(rv*f₂/S^2)+(3/2)*(rvv*f₁/S^2)-(3/4)*(rv^2*f₁/S^4)+
        (1/2)*(f*rvvv/S^2)-(3/4)*(f*rv*rvv/S^4))
      ((3/8)*(f*rv^3/S^6))
    norm_num [abs_mul,abs_div] at h₁ h₂ h₃ h₄ h₅ h₆ b₁ b₂ b₃ b₄ b₅ b₆
    have hAT : 0 ≤ A*T := by positivity
    have hAJT : 0 ≤ A*J*T := by positivity
    have hf₃' : |f₃| ≤ A*T := hf₃.trans_eq (by dsimp only [T]; ring)
    nlinarith only [hf₃',b₁,b₂,b₃,b₄,b₅,b₆,h₁,h₂,h₃,h₄,h₅,h₆,hAT,hAJT]
  rw [abs_div,abs_of_pos hS] at hBound
  exact ((div_le_iff₀ hS).mp hBound).trans_eq (by dsimp only [T]; ring)

end CriticalCollapse.RrChainA
