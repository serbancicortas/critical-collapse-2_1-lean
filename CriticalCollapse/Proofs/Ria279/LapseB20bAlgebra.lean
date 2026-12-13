module

public import CriticalCollapse.Proofs.Ria279.LapseSecondFormula

@[expose] public section
namespace CriticalCollapse.Ria279

/-- Graph node RIB-LAPSE2B, B15 weight conversion (RI-GAPS-B L184):
the product-power lapse error is V times the ratio-power weight. -/
theorem ribLapse2B_B15_weight {U V a : ℝ} (hU : 0 < U) (hV : 0 < V) :
    U^a*V^(-a+1) = V*(U/V)^a := by
  rw [Real.rpow_add_one hV.ne',Real.rpow_neg hV.le,Real.div_rpow hU.le hV.le]
  ring

/-- Graph node RIB-LAPSE2B, B20b (RI-GAPS-B L183–189):
the three terms of the exact lapse subtraction each have the source
X^(2d+3/2) weight; the first and third use B15. -/
theorem ribLapse2B_pointwise {R U V x d Λ CB CL CC CA Ω ΩG L LG Lv LGv W : ℝ}
    (hR : 0 ≤ R) (hV : 0 < V) (hRU : R ≤ U) (hUV : U/V = x) (hx : 1 ≤ x)
    (hd : 0 ≤ d) (hCB : 0 ≤ CB) (hCL : 0 ≤ CL) (hCC : 0 ≤ CC) (hCA : 0 ≤ CA)
    (hΩ : |Ω-ΩG| ≤ CB*R*V*x^(2*d+1/2)) (hΩG : |ΩG| ≤ x^d)
    (hL : |L| ≤ CL/V) (hLG : |LG| ≤ 1/V)
    (hLv : |Lv| ≤ CC/V^2) (hLerr : |L-LG| ≤ CB*R*x^(d+1/2))
    (hLverr : |Lv-LGv+Λ/2| ≤ CA*x^(d+1))
    (he : W = (Ω-ΩG)*(Lv+L^2)+ΩG*((Lv-LGv)+(L-LG)*(L+LG))) :
    |W| ≤ (CB*(CC+CL^2)+(|Λ|/2+CA)+CB*(CL+1))*x^(2*d+3/2) := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hrv : R/V ≤ x := by rw [← hUV]; exact div_le_div_of_nonneg_right hRU hV.le
  have hpow (a b : ℝ) : x^a*x^b = x^(a+b) := (Real.rpow_add hx0 a b).symm
  have h1 : |(Ω-ΩG)*(Lv+L^2)| ≤ CB*(CC+CL^2)*x^(2*d+3/2) := by
    have hsum : |Lv+L^2| ≤ (CC+CL^2)/V^2 := by
      have hh := abs_add_le Lv (L^2)
      rw [abs_pow] at hh
      have hp := pow_le_pow_left₀ (abs_nonneg L) hL 2
      have heq : CC/V^2+(CL/V)^2 = (CC+CL^2)/V^2 := by ring
      rw [← heq]
      linarith only [hh,hp,hLv]
    rw [abs_mul]
    calc
      _ ≤ (CB*R*V*x^(2*d+1/2))*((CC+CL^2)/V^2) := by gcongr
      _ = (CB*(CC+CL^2))*x^(2*d+1/2)*(R/V) := by field_simp
      _ ≤ (CB*(CC+CL^2))*x^(2*d+1/2)*x := by gcongr
      _ = (CB*(CC+CL^2))*(x^(2*d+1/2)*x) := by ring
      _ = _ := by rw [← Real.rpow_add_one hx0.ne',show 2*d+1/2+1 = 2*d+3/2 by ring]
  have h2 : |ΩG*(Lv-LGv)| ≤ (|Λ|/2+CA)*x^(2*d+3/2) := by
    have herr : |Lv-LGv| ≤ |Λ|/2+CA*x^(d+1) := by
      have hh := abs_sub (Lv-LGv+Λ/2) (Λ/2)
      rw [show Lv-LGv+Λ/2-Λ/2 = Lv-LGv by ring,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at hh
      linarith only [hh,hLverr]
    have hm1 := Real.rpow_le_rpow_of_exponent_le hx (show d ≤ 2*d+3/2 by linarith only [hd])
    have hm2 := Real.rpow_le_rpow_of_exponent_le hx (show 2*d+1 ≤ 2*d+3/2 by linarith)
    rw [abs_mul]
    calc
      _ ≤ x^d*(|Λ|/2+CA*x^(d+1)) := by gcongr
      _ = (|Λ|/2)*x^d+CA*x^(2*d+1) := by rw [mul_add,show x^d*(CA*x^(d+1)) = CA*(x^d*x^(d+1)) by ring,hpow,show d+(d+1) = 2*d+1 by ring]; ring
      _ ≤ (|Λ|/2)*x^(2*d+3/2)+CA*x^(2*d+3/2) := by gcongr
      _ = _ := by ring
  have h3 : |ΩG*((L-LG)*(L+LG))| ≤ CB*(CL+1)*x^(2*d+3/2) := by
    have hsum : |L+LG| ≤ (CL+1)/V := by
      have hh := (abs_add_le L LG).trans (add_le_add hL hLG)
      convert hh using 1; ring
    rw [abs_mul,abs_mul]
    calc
      _ ≤ x^d*((CB*R*x^(d+1/2))*((CL+1)/V)) := by gcongr
      _ = (CB*(CL+1))*(x^d*x^(d+1/2))*(R/V) := by ring
      _ ≤ (CB*(CL+1))*(x^d*x^(d+1/2))*x := by gcongr
      _ = (CB*(CL+1))*((x^d*x^(d+1/2))*x) := by ring
      _ = _ := by rw [hpow,← Real.rpow_add_one hx0.ne',show d+(d+1/2)+1 = 2*d+3/2 by ring]
  have ee : W = (Ω-ΩG)*(Lv+L^2)+ΩG*(Lv-LGv)+ΩG*((L-LG)*(L+LG)) := by rw [he]; ring
  rw [ee]
  have hh := abs_add_le ((Ω-ΩG)*(Lv+L^2)+ΩG*(Lv-LGv)) (ΩG*((L-LG)*(L+LG)))
  have hh2 := abs_add_le ((Ω-ΩG)*(Lv+L^2)) (ΩG*(Lv-LGv))
  nlinarith only [hh,hh2,h1,h2,h3]

end CriticalCollapse.Ria279
