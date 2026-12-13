module

public import CriticalCollapse.Proofs.Ria279.C3RadiusWeights

@[expose] public section
namespace CriticalCollapse.Ria279

/-- Graph node RIB-C3R, lapse groups (c),(d),(e)
(RI-GAPS-B L196–216): B20a and its crude form control the three
remaining terms in the complete Ray-v subtraction. -/
theorem ribC3r_lapseGroups {R U V X C CR CL CC E Λ p rvv L Lv LGv : ℝ}
    (hR : 0 ≤ R) (hV : 0 < V) (hVU : V ≤ U) (hRU : R ≤ U) (hX : 1 ≤ X)
    (hC : 0 ≤ C) (hCR : 0 ≤ CR) (hCL : 0 ≤ CL) (hCC : 0 ≤ CC) (hE : 0 ≤ E)
    (hp : |p| ≤ C*R^2*X) (hrvv : |rvv| ≤ CR*R*X*U/V)
    (hL : |L| ≤ CL/V) (hLv : |Lv| ≤ CC/V^2)
    (hErr : |Lv-LGv+Λ/2| ≤ E*X*U/V) :
    |rvv*L+p*Lv+(1/2)*(Lv-LGv)| ≤
      (CR*CL+C*CC+(|Λ|/2+E)/2)*X*(U/V)^2 := by
  have hU0 : 0 ≤ U := hV.le.trans hVU
  have hX0 : 0 ≤ X := by linarith only [hX]
  have hx : 1 ≤ U/V := (one_le_div hV).2 hVU
  have hy : 1 ≤ (U/V)^2 := one_le_pow₀ hx
  have hxy : U/V ≤ (U/V)^2 := by nlinarith only [hx,sq_nonneg (U/V-1)]
  have hXY : 1 ≤ X*(U/V)^2 := hX.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hy hX0)
  have b1 : |rvv*L| ≤ CR*CL*X*(U/V)^2 := by
    rw [abs_mul]
    calc
      _ ≤ (CR*R*X*U/V)*(CL/V) := by gcongr
      _ ≤ (CR*U*X*U/V)*(CL/V) := by gcongr
      _ = _ := by ring
  have b2 : |p*Lv| ≤ C*CC*X*(U/V)^2 := by
    rw [abs_mul]
    calc
      _ ≤ (C*R^2*X)*(CC/V^2) := by gcongr
      _ ≤ (C*U^2*X)*(CC/V^2) := by gcongr
      _ = _ := by ring
  have b3 : |Lv-LGv| ≤ (|Λ|/2+E)*X*(U/V)^2 := by
    have hh := abs_sub (Lv-LGv+Λ/2) (Λ/2)
    rw [show Lv-LGv+Λ/2-Λ/2 = Lv-LGv by ring,abs_div,
      abs_of_pos (by norm_num : (0:ℝ)<2)] at hh
    have hm := mul_le_mul_of_nonneg_left hxy (show 0 ≤ E*X by positivity)
    have hm2 := mul_le_mul_of_nonneg_left hXY (show 0 ≤ |Λ|/2 by positivity)
    have hrw : E*X*U/V = E*X*(U/V) := by ring
    rw [hrw] at hErr
    nlinarith only [hh,hErr,hm,hm2]
  have hh := abs_add_le (rvv*L+p*Lv) ((1/2)*(Lv-LGv))
  have hh2 := abs_add_le (rvv*L) (p*Lv)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)] at hh
  nlinarith only [hh,hh2,b1,b2,b3]

end CriticalCollapse.Ria279
