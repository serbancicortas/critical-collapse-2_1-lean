module

public import CriticalCollapse.Proofs.MgEndB.PsiEnergies

@[expose] public section
namespace CriticalCollapse.MgEndB

/-- MG-PSIp#gronwall, MASS-GAP L1157: Young's inequality with the
source's exact one-hundredth and twenty-five coefficients. -/
theorem psi_young {x y q : ℝ} (hq : 0 < q) :
    x*y ≤ x^2/(100*q)+25*q*y^2 := by
  have hh : 0 ≤ (x-50*q*y)^2/(100*q) := by positivity
  have he : x^2/(100*q)+25*q*y^2-x*y = (x-50*q*y)^2/(100*q) := by
    field_simp; ring
  linarith only [hh,he]

/-- MG-PSIp#gronwall, MASS-GAP L1157: radial-power form of the
source and mixed-term Young bounds, with no smallness of the radius. -/
theorem psi_power_young {x y b σ a : ℝ} (hb : 0 < b) :
    b^(-σ)*x*y ≤ (1/100:ℝ)*b^(-σ-a)*x^2 +25*b^(-σ+a)*y^2 := by
  have hh := mul_le_mul_of_nonneg_left (psi_young (x:=x) (y:=y)
    (Real.rpow_pos_of_pos hb a)) (Real.rpow_nonneg hb.le (-σ))
  have hp1 : b^(-σ)/b^a = b^(-σ-a) := (Real.rpow_sub hb (-σ) a).symm
  have hp2 : b^(-σ)*b^a = b^(-σ+a) := (Real.rpow_add hb (-σ) a).symm
  calc
    _ ≤ b^(-σ)*(x^2/(100*b^a)+25*b^a*y^2) := by simpa only [mul_assoc] using hh
    _ = (1/100:ℝ)*(b^(-σ)/b^a)*x^2+25*(b^(-σ)*b^a)*y^2 := by ring
    _ = _ := by rw [hp1,hp2]

end CriticalCollapse.MgEndB
