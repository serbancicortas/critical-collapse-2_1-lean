module

public import CriticalCollapse.Proofs.RrChainD.JDataPolynomial

@[expose] public section
namespace CriticalCollapse.RrChainD

/-- STRIP2-J data products (STRIP2-CLOSE section 5.2): undo the
dimensionless calculation for all five source monomials. Here
x=T^(a+1), y=W^(m-1)T^(-1/2), z=W^(m-1-m/(a+2)).
The transition estimate retains the complete positive denominator. -/
theorem strip2J_dataProductsOfScales {T W x y z loss : ℝ}
    (hT : 0 < T) (hW : 0 < W) (hx : 0 < x) (hx1 : x ≤ 1)
    (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hxW : x*W ≤ 1) (hyW : y*W ≤ 1) (hzW : z*W ≤ 1)
    (hloss : 1 ≤ loss)
    (htransition : (T*y^2*W/(T*x+T*y^2*W))*(z*W) ≤ loss*(y*W)) :
    let D := T*x+T*y^2*W
    let P1 := x+y
    let P2 := x^2+y/W
    let R2 := T*x^2+T*x*z+T*y^2
    let L1 := x+z
    let L2 := x^2+z/W
    let L3 := x^3+z/W+y/W^2
    P1^2*L1 ≤ 24*loss*L3 ∧
    T*P1*P2*L1/D ≤ 24*loss*L3 ∧
    T*P1^2*R2*L1/D^2 ≤ 24*loss*L3 ∧
    T*P1^2*L2/D ≤ 24*loss*L3 ∧
    T^2*P1^4*L1/D^2 ≤ 24*loss*L3 := by
  let D := T*x+T*y^2*W
  have hD : 0 < D := by dsimp [D]; positivity
  have H := strip2J_dimensionlessDataProducts
    (X := x*W) (Y := y*W) (Z := z*W)
    (u := T*x/D) (t := T*y^2*W/D) (ell := W*T*(x+y)^2/D)
    (mul_pos hx hW) hxW (mul_nonneg hy hW.le) hyW
    (mul_nonneg hz hW.le) hzW (by positivity) (by positivity)
    (by dsimp [D]; field_simp)
    (by field_simp)
    (by field_simp) hloss htransition
  obtain ⟨H1,H2,H3,H4,H5⟩ := H
  have hQ : x^3+y/W^2+x*z/W ≤ x^3+z/W+y/W^2 := by
    have HX := mul_le_mul_of_nonneg_right hx1 (div_nonneg hz hW.le)
    simp only [← mul_div_assoc,one_mul] at HX
    linarith only [HX]
  have liftBound {b : ℝ} (hb : b ≤ 24*loss*(x^3+y/W^2+x*z/W)) :
      b ≤ 24*loss*(x^3+z/W+y/W^2) :=
    hb.trans (mul_le_mul_of_nonneg_left hQ (by positivity))
  dsimp only
  refine ⟨liftBound ?_,liftBound ?_,liftBound ?_,liftBound ?_,liftBound ?_⟩
  · convert mul_le_mul_of_nonneg_right H1 (by positivity : 0 ≤ 1/W^3) using 1 <;>
      field_simp
  · convert mul_le_mul_of_nonneg_right H2 (by positivity : 0 ≤ 1/W^3) using 1 <;>
      first | rfl | (dsimp [D]; field_simp) | field_simp
  · convert mul_le_mul_of_nonneg_right H3 (by positivity : 0 ≤ 1/W^3) using 1 <;>
      first | rfl | (dsimp [D]; field_simp) | field_simp
  · convert mul_le_mul_of_nonneg_right H4 (by positivity : 0 ≤ 1/W^3) using 1 <;>
      first | rfl | (dsimp [D]; field_simp) | field_simp
  · convert mul_le_mul_of_nonneg_right H5 (by positivity : 0 ≤ 1/W^3) using 1 <;>
      first | rfl | (dsimp [D]; field_simp) | field_simp

end CriticalCollapse.RrChainD
