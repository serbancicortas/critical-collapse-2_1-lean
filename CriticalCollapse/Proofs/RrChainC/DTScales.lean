module

public import CriticalCollapse.Proofs.RrChainC.DTPolynomial

@[expose] public section
namespace CriticalCollapse.RrChainC

/-- Graph node STRIP2-DT (STRIP2-CLOSE §3.1–3.3, §4.4): undoing the
dimensionless calculation gives all ten checked products and the second
lapse quotient, with the full positive denominator. The scales are
x=T^(a+1), y=W^(n-1)T^(-1/2), z=W^(n-1-n/(a+2)). -/
theorem strip2Dt_productsOfScales {T W x y z : ℝ}
    (hT : 0 < T) (hW : 0 < W) (hx : 0 < x) (hy : 0 ≤ y)
    (hxW : x*W ≤ 1) (hyz : y ≤ z) (hzW : z*W ≤ 1) :
    let D := T*x+T*y^2*W
    let P1 := x+y
    let R2 := T*x^2+T*x*z+T*y^2
    let P2 := x^2+y/W
    let R3 := T*x^3+T*x*z/W+T*y^2/W
    let P3 := x^3+y/W^2+x*z/W
    T*P1^2 ≤ 2*R2 ∧
    T*P1^3/D ≤ 4*P2 ∧
    D*P1^2 ≤ 6*R3 ∧
    T*P1*P2 ≤ 2*R3 ∧
    T*P1^2*R2/D ≤ 6*R3 ∧
    T^2*P1^4/D ≤ 16*R3 ∧
    P1^3 ≤ 4*P3 ∧
    T*P1^2*P2/D ≤ 6*P3 ∧
    T*P1^3*R2/D^2 ≤ 20*P3 ∧
    T^2*P1^5/D^2 ≤ 24*P3 ∧
    T*P1^2*(x+z)/D ≤ 6*(x^2+z/W) := by
  let D := T*x+T*y^2*W
  have hD : 0 < D := by simp only [D]; positivity
  have hz : 0 ≤ z := hy.trans hyz
  have hY1 : y*W ≤ 1 := (mul_le_mul_of_nonneg_right hyz hW.le).trans hzW
  have H := strip2Dt_dimensionlessProducts
    (X := x*W) (Y := y*W) (Z := z*W) (u := T*x/D)
    (t := T*y^2*W/D) (ell := W*T*(x+y)^2/D)
    (mul_pos hx hW) hxW (mul_nonneg hy hW.le) hY1
    (mul_le_mul_of_nonneg_right hyz hW.le) hzW
    (by positivity) (by positivity)
    (by dsimp [D]; field_simp)
    (by field_simp)
    (by field_simp)
  obtain ⟨H1,H2,H3,H4,H5,H6,H7,H8,H9,H10,H11⟩ := H
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · convert mul_le_mul_of_nonneg_right H1 (by positivity : 0 ≤ D/(x*W^2)) using 1 <;>
      first | rfl | (dsimp [D]; field_simp) | field_simp
  · convert mul_le_mul_of_nonneg_right H2 (by positivity : 0 ≤ 1/(x*W^3)) using 1 <;>
      first | rfl | (dsimp [D]; field_simp) | field_simp
  · convert mul_le_mul_of_nonneg_right H3 (by positivity : 0 ≤ D/W^2) using 1 <;>
      first | rfl | (dsimp [D]; field_simp) | field_simp
  · convert mul_le_mul_of_nonneg_right H4 (by positivity : 0 ≤ D/(x*W^3)) using 1 <;>
      first | rfl | (dsimp [D]; field_simp) | field_simp
  · convert mul_le_mul_of_nonneg_right H5 (by positivity : 0 ≤ D/W^2) using 1 <;>
      first | rfl | (dsimp [D]; field_simp) | field_simp
  · convert mul_le_mul_of_nonneg_right H6 (by positivity : 0 ≤ D/W^2) using 1 <;>
      first | rfl | (dsimp [D]; field_simp) | field_simp
  · convert mul_le_mul_of_nonneg_right H7 (by positivity : 0 ≤ 1/W^3) using 1 <;>
      first | rfl | (dsimp [D]; field_simp) | field_simp
  · convert mul_le_mul_of_nonneg_right H8 (by positivity : 0 ≤ 1/W^3) using 1 <;>
      first | rfl | (dsimp [D]; field_simp) | field_simp
  · convert mul_le_mul_of_nonneg_right H9 (by positivity : 0 ≤ 1/W^3) using 1 <;>
      first | rfl | (dsimp [D]; field_simp) | field_simp
  · convert mul_le_mul_of_nonneg_right H10 (by positivity : 0 ≤ 1/W^3) using 1 <;>
      first | rfl | (dsimp [D]; field_simp) | field_simp
  · convert mul_le_mul_of_nonneg_right H11 (by positivity : 0 ≤ 1/W^2) using 1 <;>
      first | rfl | (dsimp [D]; field_simp) | field_simp

end CriticalCollapse.RrChainC
