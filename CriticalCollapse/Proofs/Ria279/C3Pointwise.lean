module

public import CriticalCollapse.Proofs.Ria279.C3ScalarAlgebra
public import CriticalCollapse.Proofs.Ria279.C3LapseAlgebra

@[expose] public section
namespace CriticalCollapse.Ria279

/-- Graph node RIB-C3R, P-B21 (RI-GAPS-B L205–218):
the complete five-group Ray-v subtraction yields the third radius bound. -/
theorem ribC3r_pointwise {R U V G X C T P P2 CA CR CL CC E Λ p e a h g A F rG rvv L Lv LGv W : ℝ}
    (hR : 0 ≤ R) (hU : 0 < U) (hV : 0 < V) (hVU : V ≤ U) (hRU : R ≤ U)
    (hG : 0 ≤ G) (hGV : G ≤ 1/V) (hG2 : U*V*G^2 = 1) (hX : 1 ≤ X)
    (hC : 0 ≤ C) (hT : 0 ≤ T) (hP : 0 ≤ P) (hP2 : 0 ≤ P2) (hCA : 0 ≤ CA)
    (hCR : 0 ≤ CR) (hCL : 0 ≤ CL) (hCC : 0 ≤ CC) (hE : 0 ≤ E)
    (hsmall : R^2*X ≤ 1) (hp : |p| ≤ C*R^2*X) (he : |e| ≤ C*R^3*X)
    (ha : |a| ≤ P*G) (hh : |h| ≤ P2*G/V) (hg : |g| ≤ G)
    (hA : |A| ≤ T*R^2*X*G) (hF : |F| ≤ CA*R*X/V) (hrG : |rG| ≤ 2*R)
    (hrvv : |rvv| ≤ CR*R*X*U/V) (hL : |L| ≤ CL/V) (hLv : |Lv| ≤ CC/V^2)
    (hErr : |Lv-LGv+Λ/2| ≤ E*X*U/V)
    (hW : W = -(p*a^2+(1/2)*A*(2*g+A))-
      2*(e*a*h+rG*(A*h+g*F))+rvv*L+p*Lv+(1/2)*(Lv-LGv)) :
    |W| ≤ ((C*P^2+T+T^2/2)+2*(C*P*P2+2*T*P2+2*CA)+
      (CR*CL+C*CC+(|Λ|/2+E)/2))*X*(U/V)^2 := by
  obtain ⟨hw1,hw2,hw3⟩ := ribC3r_weightComparisons hR hU hV hRU hG hGV hG2
  have hs := ribC3r_scalarGroups hR hV hG (show 0 ≤ X by linarith only [hX])
    hC hT hP hP2 hCA hw1 hw2 hw3 hsmall hp he ha hh hg hA hF hrG
  have hl := ribC3r_lapseGroups hR hV hVU hRU hX hC hCR hCL hCC hE hp hrvv hL hLv hErr
  have heq : W = (-(p*a^2+(1/2)*A*(2*g+A))-2*(e*a*h+rG*(A*h+g*F)))+
      (rvv*L+p*Lv+(1/2)*(Lv-LGv)) := by rw [hW]; ring
  rw [heq]
  have h1 := abs_add_le (-(p*a^2+(1/2)*A*(2*g+A))-2*(e*a*h+rG*(A*h+g*F)))
    (rvv*L+p*Lv+(1/2)*(Lv-LGv))
  have h2 := abs_sub (-(p*a^2+(1/2)*A*(2*g+A))) (2*(e*a*h+rG*(A*h+g*F)))
  rw [abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at h2
  nlinarith only [h1,h2,hs.1,hs.2,hl]

end CriticalCollapse.Ria279
