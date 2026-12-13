module

public import CriticalCollapse.Proofs.Ria279.C3Pointwise

@[expose] public section
namespace CriticalCollapse.Ria279

/-- Graph node RIB-C3R, REVIEW K-1 (RI-GAPS-B L205–218):
the lapse groups use only the crude second log-lapse bound and the
weakened error bound with the full third-radius weight. -/
theorem ribC3r_lapseGroups_weak {R U V X C CR CL CC E p rvv L Lv LGv : ℝ}
    (hR : 0 ≤ R) (hV : 0 < V) (hRU : R ≤ U) (hX : 0 ≤ X)
    (hC : 0 ≤ C) (hCR : 0 ≤ CR) (hCL : 0 ≤ CL) (hCC : 0 ≤ CC)
    (hp : |p| ≤ C*R^2*X) (hrvv : |rvv| ≤ CR*R*X*U/V)
    (hL : |L| ≤ CL/V) (hLv : |Lv| ≤ CC/V^2)
    (hErr : |Lv-LGv| ≤ E*X*(U/V)^2) :
    |rvv*L+p*Lv+(1/2)*(Lv-LGv)| ≤
      (CR*CL+C*CC+E/2)*X*(U/V)^2 := by
  have hU : 0 ≤ U := hR.trans hRU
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
  have hh := abs_add_le (rvv*L+p*Lv) ((1/2)*(Lv-LGv))
  have hi := abs_add_le (rvv*L) (p*Lv)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)] at hh
  nlinarith only [hh,hi,b1,b2,hErr]

/-- Graph node RIB-C3R, Lemma P-B21 with REVIEW K-1's exact weakened
lapse inputs (RI-GAPS-B L205–218): the five subtraction groups have the
third-radius weight, without an anomalous B20a premise. -/
theorem ribC3r_pointwise_weak {R U V G X C T P P2 CA CR CL CC E p e a h g A F rG rvv L Lv LGv W : ℝ}
    (hR : 0 ≤ R) (hU : 0 < U) (hV : 0 < V) (hRU : R ≤ U)
    (hG : 0 ≤ G) (hGV : G ≤ 1/V) (hG2 : U*V*G^2 = 1) (hX : 0 ≤ X)
    (hC : 0 ≤ C) (hT : 0 ≤ T) (hP : 0 ≤ P) (hP2 : 0 ≤ P2) (hCA : 0 ≤ CA)
    (hCR : 0 ≤ CR) (hCL : 0 ≤ CL) (hCC : 0 ≤ CC)
    (hsmall : R^2*X ≤ 1) (hp : |p| ≤ C*R^2*X) (he : |e| ≤ C*R^3*X)
    (ha : |a| ≤ P*G) (hh : |h| ≤ P2*G/V) (hg : |g| ≤ G)
    (hA : |A| ≤ T*R^2*X*G) (hF : |F| ≤ CA*R*X/V) (hrG : |rG| ≤ 2*R)
    (hrvv : |rvv| ≤ CR*R*X*U/V) (hL : |L| ≤ CL/V) (hLv : |Lv| ≤ CC/V^2)
    (hErr : |Lv-LGv| ≤ E*X*(U/V)^2)
    (hW : W = -(p*a^2+(1/2)*A*(2*g+A))-
      2*(e*a*h+rG*(A*h+g*F))+rvv*L+p*Lv+(1/2)*(Lv-LGv)) :
    |W| ≤ ((C*P^2+T+T^2/2)+2*(C*P*P2+2*T*P2+2*CA)+
      (CR*CL+C*CC+E/2))*X*(U/V)^2 := by
  obtain ⟨hw1,hw2,hw3⟩ := ribC3r_weightComparisons hR hU hV hRU hG hGV hG2
  have hs := ribC3r_scalarGroups hR hV hG hX
    hC hT hP hP2 hCA hw1 hw2 hw3 hsmall hp he ha hh hg hA hF hrG
  have hl := ribC3r_lapseGroups_weak hR hV hRU hX hC hCR hCL hCC hp hrvv hL hLv hErr
  rw [hW]
  have h1 := abs_add_le (-(p*a^2+(1/2)*A*(2*g+A))-2*(e*a*h+rG*(A*h+g*F)))
    (rvv*L+p*Lv+(1/2)*(Lv-LGv))
  have h2 := abs_sub (-(p*a^2+(1/2)*A*(2*g+A))) (2*(e*a*h+rG*(A*h+g*F)))
  rw [abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at h2
  have heq : -(p*a^2+(1/2)*A*(2*g+A))-2*(e*a*h+rG*(A*h+g*F))+rvv*L+p*Lv+(1/2)*(Lv-LGv) =
      (-(p*a^2+(1/2)*A*(2*g+A))-2*(e*a*h+rG*(A*h+g*F)))+(rvv*L+p*Lv+(1/2)*(Lv-LGv)) := by ring
  rw [heq]
  nlinarith only [h1,h2,hs.1,hs.2,hl]

end CriticalCollapse.Ria279
