module

public import CriticalCollapse.Proofs.Ria279.LapseSecondFormula

@[expose] public section
namespace CriticalCollapse.Ria279

/-- Graph node RIB-LAPSE2, crude lapse weight (RI-GAPS-B L182):
X^d/V^2 is the displayed product-power weight T prime. -/
theorem ribLapse2_Tprime_weight {U V d : ℝ} (hU : 0 < U) (hV : 0 < V) :
    (U/V)^d/V^2 = U^d*V^(-d-2) := by
  calc
    _ = U^d/(V^d*V^2) := by rw [Real.div_rpow hU.le hV.le]; ring
    _ = U^d/V^(d+2) := by rw [Real.rpow_add hV,Real.rpow_two]
    _ = _ := by rw [div_eq_mul_inv,← Real.rpow_neg hV.le]; congr 2; ring

/-- Graph node RIB-LAPSE2, crude B20 forms (RI-GAPS-B L181–182):
the Region I smallness converts the second log-lapse error weight to
V^(-2), and the logarithmic product formula gives the crude lapse bound. -/
theorem ribLapse2_crude_pointwise {U V x d Λ C A B Ω L Lv LGv Ωvv : ℝ}
    (hV : 0 < V) (hVU : V ≤ U) (hU1 : U ≤ 1) (hUV : U/V = x) (hx : 0 < x)
    (hC : 0 ≤ C) (hA : 0 ≤ A) (_hB : 0 ≤ B)
    (hsmall : U^2*x^d ≤ 1) (hΩ0 : 0 ≤ Ω) (hΩ : Ω ≤ C*x^d)
    (herr : |Lv-LGv+Λ/2| ≤ A*x^(d+1)) (hBG : |LGv| ≤ 1/V^2)
    (hL : |L| ≤ B/V) (he : Ωvv = Ω*(Lv+L^2)) :
    |Lv| ≤ (1+|Λ|/2+A)/V^2 ∧
      |Ωvv| ≤ C*((1+|Λ|/2+A)+B^2)*x^d/V^2 := by
  have hU0 : 0 ≤ U := hV.le.trans hVU
  have hV1 : V ≤ 1 := hVU.trans hU1
  have hxV : x*V = U := ((div_eq_iff hV.ne').mp hUV).symm
  have hs : x^(d+1)*V^2 ≤ 1 := by
    rw [Real.rpow_add_one hx.ne']
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hVU hU0)
      (Real.rpow_nonneg hx.le d)
    have heq : x^d*x*V^2 = U*V*x^d := by rw [show x^d*x*V^2 = (x*V)*V*x^d by ring,hxV]
    rw [heq]
    exact (by nlinarith only [hh] : U*V*x^d ≤ U^2*x^d).trans hsmall
  have hLv : |Lv| ≤ (1+|Λ|/2+A)/V^2 := by
    have hh := abs_sub (Lv-LGv+Λ/2) (Λ/2-LGv)
    rw [show Lv-LGv+Λ/2-(Λ/2-LGv) = Lv by ring] at hh
    have hh2 := abs_sub (Λ/2) LGv
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at hh2
    have h1 := mul_le_mul_of_nonneg_right herr (sq_nonneg V)
    have h2 := mul_le_mul_of_nonneg_right hBG (sq_nonneg V)
    have heV : (1/V^2)*V^2 = 1 := by field_simp
    rw [heV] at h2
    have h3 := mul_le_mul_of_nonneg_left hs hA
    have h4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hV.le hV1 2)
      (show 0 ≤ |Λ|/2 by positivity)
    apply (le_div_iff₀ (sq_pos_of_pos hV)).2
    have hh3 := mul_le_mul_of_nonneg_right hh (sq_nonneg V)
    have hh4 := mul_le_mul_of_nonneg_right hh2 (sq_nonneg V)
    nlinarith only [hh3,hh4,h1,h2,h3,h4]
  refine ⟨hLv,?_⟩
  have hsq := pow_le_pow_left₀ (abs_nonneg L) hL 2
  have hsum : |Lv+L^2| ≤ ((1+|Λ|/2+A)+B^2)/V^2 := by
    have hh := abs_add_le Lv (L^2)
    rw [abs_pow] at hh
    have heq : (1+|Λ|/2+A)/V^2+(B/V)^2 = ((1+|Λ|/2+A)+B^2)/V^2 := by ring
    rw [← heq]
    linarith only [hh,hLv,hsq]
  rw [he,abs_mul,abs_of_nonneg hΩ0]
  calc
    _ ≤ (C*x^d)*(((1+|Λ|/2+A)+B^2)/V^2) := by gcongr
    _ = _ := by ring

end CriticalCollapse.Ria279
