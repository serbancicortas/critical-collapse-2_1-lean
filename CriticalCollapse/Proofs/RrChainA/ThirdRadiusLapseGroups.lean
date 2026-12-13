module

public import CriticalCollapse.Proofs.Ria279.C3LapseAlgebra

@[expose] public section
namespace CriticalCollapse.RrChainA
open Ria279

/-- R63B-4 K5g, three lapse terms of the differentiated Ray equation.
A signed second lapse estimate controls the clean terms, and the
retained anomaly is absorbed at the third-radius weight. -/
theorem r63b4_thirdRadiusLapseGroups {R U V X C CR CL CC E H Λ p rvv L Lv LGv a : ℝ}
    (hR : 0 ≤ R) (hV : 0 < V) (hVU : V ≤ U) (hRU : R ≤ U) (hX : 1 ≤ X)
    (hC : 0 ≤ C) (hCR : 0 ≤ CR) (hCL : 0 ≤ CL) (hCC : 0 ≤ CC) (hE : 0 ≤ E)
    (hp : |p| ≤ C*R^2*X) (hrvv : |rvv| ≤ CR*R*X*U/V)
    (hL : |L| ≤ CL/V) (hLv : |Lv| ≤ CC/V^2)
    (hErr : |Lv-LGv+Λ/2-a| ≤ E*X*U/V)
    (hAnomaly : |a| ≤ H*X*(U/V)^2) :
    |rvv*L+p*Lv+(1/2)*(Lv-LGv)| ≤
      (CR*CL+C*CC+(|Λ|/2+E+H)/2)*X*(U/V)^2 := by
  have hErr' : |Lv-(LGv+a)+Λ/2| ≤ E*X*U/V := by
    rwa [show Lv-(LGv+a)+Λ/2 = Lv-LGv+Λ/2-a by ring]
  have hClean := ribC3r_lapseGroups hR hV hVU hRU hX hC hCR hCL hCC hE hp hrvv hL hLv hErr'
  have hOne : |(1/2:ℝ)*a| ≤ (1/2)*(H*X*(U/V)^2) := by
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    exact mul_le_mul_of_nonneg_left hAnomaly (by norm_num)
  calc
    _ = |(rvv*L+p*Lv+(1/2)*(Lv-(LGv+a)))+(1/2)*a| := by congr 1; ring
    _ ≤ _ := ((abs_add_le _ _).trans (add_le_add hClean hOne)).trans_eq (by ring)

end CriticalCollapse.RrChainA
