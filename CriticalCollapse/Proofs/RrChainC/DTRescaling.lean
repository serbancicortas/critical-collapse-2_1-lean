module

public import CriticalCollapse.Proofs.RrChainC.DTScales

@[expose] public section
namespace CriticalCollapse.RrChainC

/-- Graph node STRIP2-DT (STRIP2-CLOSE §3.3 and §4.4): all ten
checked data products and the second lapse quotient for an arbitrary
source width constant K. Every coefficient is explicit and depends on K
only, before T or the cone point is chosen. -/
theorem strip2Dt_productsWithWidth {K T W x y z : ℝ}
    (hK : 1 ≤ K) (hT : 0 < T) (hW : 0 < W) (hx : 0 < x) (hy : 0 ≤ y)
    (hxW : x*W ≤ 1) (hyz : y ≤ K*z) (hzW : z*W ≤ 1) (hz : 0 ≤ z) :
    let D := T*x+T*y^2*W
    let P1 := x+y
    let R2 := T*x^2+T*x*z+T*y^2
    let P2 := x^2+y/W
    let R3 := T*x^3+T*x*z/W+T*y^2/W
    let P3 := x^3+y/W^2+x*z/W
    T*P1^2 ≤ 2*K^2*R2 ∧
    T*P1^3/D ≤ 4*K^4*P2 ∧
    D*P1^2 ≤ 6*K^4*R3 ∧
    T*P1*P2 ≤ 2*K^4*R3 ∧
    T*P1^2*R2/D ≤ 6*K^4*R3 ∧
    T^2*P1^4/D ≤ 16*K^4*R3 ∧
    P1^3 ≤ 4*K^6*P3 ∧
    T*P1^2*P2/D ≤ 6*K^6*P3 ∧
    T*P1^3*R2/D^2 ≤ 20*K^6*P3 ∧
    T^2*P1^5/D^2 ≤ 24*K^6*P3 ∧
    T*P1^2*(x+z)/D ≤ 6*K^4*(x^2+z/W) := by
  have hK0 : 0 < K := by linarith
  have hK2 : 1 ≤ K^2 := one_le_pow₀ hK
  have hK4 : 1 ≤ K^4 := one_le_pow₀ hK
  let Tp := T*K^2
  let xp := x/K^2
  let yp := y/K
  let D := T*x+T*y^2*W
  let P := xp+yp
  let Q := xp^2+yp/W
  let A := Tp*xp^2+Tp*xp*z+Tp*yp^2
  let B := Tp*xp^3+Tp*xp*z/W+Tp*yp^2/W
  let C := xp^3+yp/W^2+xp*z/W
  have hTp : 0 < Tp := by dsimp [Tp]; positivity
  have hxp : 0 < xp := by dsimp [xp]; positivity
  have hyp : 0 ≤ yp := by dsimp [yp]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hxpx : xp ≤ x := by
    dsimp [xp]
    exact div_le_self hx.le hK2
  have hypy : yp ≤ y := by dsimp [yp]; exact div_le_self hy hK
  have H := strip2Dt_productsOfScales hTp hW hxp hyp
    ((mul_le_mul_of_nonneg_right hxpx hW.le).trans hxW)
    ((div_le_iff₀ hK0).mpr (by linarith only [hyz])) hzW
  have hDeq : Tp*xp+Tp*yp^2*W = D := by
    dsimp [Tp,xp,yp,D]
    field_simp
  rw [hDeq] at H
  change Tp*P^2 ≤ 2*A ∧ Tp*P^3/D ≤ 4*Q ∧ D*P^2 ≤ 6*B ∧
    Tp*P*Q ≤ 2*B ∧ Tp*P^2*A/D ≤ 6*B ∧ Tp^2*P^4/D ≤ 16*B ∧
    P^3 ≤ 4*C ∧ Tp*P^2*Q/D ≤ 6*C ∧ Tp*P^3*A/D^2 ≤ 20*C ∧
    Tp^2*P^5/D^2 ≤ 24*C ∧ Tp*P^2*(xp+z)/D ≤ 6*(xp^2+z/W) at H
  obtain ⟨H1,H2,H3,H4,H5,H6,H7,H8,H9,H10,H11⟩ := H
  have hP : x+y ≤ K^2*P := by
    have heq : K^2*P = x+K*y := by dsimp [P,xp,yp]; field_simp
    rw [heq]
    exact add_le_add le_rfl (le_mul_of_one_le_left hy hK)
  have hQ : x^2+y/W ≤ K^4*Q := by
    have heq : K^4*Q = x^2+K^3*(y/W) := by dsimp [Q,xp,yp]; field_simp
    rw [heq]
    exact add_le_add le_rfl (le_mul_of_one_le_left (div_nonneg hy hW.le) (one_le_pow₀ hK))
  have hA : T*x^2+T*x*z+T*y^2 ≤ K^2*A := by
    have heq : K^2*A = T*x^2+K^2*(T*x*z+T*y^2) := by
      dsimp [A,Tp,xp,yp]; field_simp; ring
    rw [heq]
    have hb := le_mul_of_one_le_left (by positivity : 0 ≤ T*x*z+T*y^2) hK2
    linarith only [hb]
  have hAle : A ≤ T*x^2+T*x*z+T*y^2 := by
    have heq : A = T*x*xp+T*x*z+T*y^2 := by
      dsimp [A,Tp,xp,yp]
      field_simp

    rw [heq]
    have hb := mul_le_mul_of_nonneg_left hxpx (mul_nonneg hT.le hx.le)
    linarith only [hb]
  have hB : B ≤ T*x^3+T*x*z/W+T*y^2/W := by
    have heq : B = T*x*xp^2+T*x*z/W+T*y^2/W := by
      dsimp [B,Tp,xp,yp]
      field_simp

    rw [heq]
    have hb := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hxp.le hxpx 2)
      (mul_nonneg hT.le hx.le)
    linarith only [hb]
  have hC : C ≤ x^3+y/W^2+x*z/W := by dsimp [C]; gcongr
  have hQle : Q ≤ x^2+y/W := by dsimp [Q]; gcongr
  have hL : x+z ≤ K^2*(xp+z) := by
    have heq : K^2*(xp+z) = x+K^2*z := by dsimp [xp]; field_simp
    rw [heq]
    exact add_le_add le_rfl (le_mul_of_one_le_left hz hK2)
  have hL2 : xp^2+z/W ≤ x^2+z/W := by gcongr
  have hP0 : 0 ≤ P := by dsimp [P]; positivity
  have hQ0 : 0 ≤ Q := by dsimp [Q]; positivity
  have hA0 : 0 ≤ A := by dsimp [A]; positivity
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · calc
      T*(x+y)^2 ≤ T*(K^2*P)^2 := by gcongr
      _ = K^2*(Tp*P^2) := by dsimp [Tp]; ring
      _ ≤ K^2*(2*A) := by gcongr
      _ ≤ 2*K^2*(T*x^2+T*x*z+T*y^2) := by
        simpa only [mul_assoc,mul_comm,mul_left_comm] using
          mul_le_mul_of_nonneg_left hAle (by positivity : 0 ≤ 2*K^2)
  · calc
      T*(x+y)^3/D ≤ T*(K^2*P)^3/D := by gcongr
      _ = K^4*(Tp*P^3/D) := by dsimp [Tp]; ring
      _ ≤ K^4*(4*Q) := by gcongr
      _ ≤ 4*K^4*(x^2+y/W) := by
        simpa only [mul_assoc,mul_comm,mul_left_comm] using
          mul_le_mul_of_nonneg_left hQle (by positivity : 0 ≤ 4*K^4)
  · calc
      D*(x+y)^2 ≤ D*(K^2*P)^2 := by gcongr
      _ = K^4*(D*P^2) := by ring
      _ ≤ K^4*(6*B) := by gcongr
      _ ≤ 6*K^4*(T*x^3+T*x*z/W+T*y^2/W) := by
        simpa only [mul_assoc,mul_comm,mul_left_comm] using
          mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ 6*K^4)
  · calc
      T*(x+y)*(x^2+y/W) ≤ T*(K^2*P)*(K^4*Q) := by gcongr
      _ = K^4*(Tp*P*Q) := by dsimp [Tp]; ring
      _ ≤ K^4*(2*B) := by gcongr
      _ ≤ 2*K^4*(T*x^3+T*x*z/W+T*y^2/W) := by
        simpa only [mul_assoc,mul_comm,mul_left_comm] using
          mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ 2*K^4)
  · calc
      T*(x+y)^2*(T*x^2+T*x*z+T*y^2)/D ≤ T*(K^2*P)^2*(K^2*A)/D := by gcongr
      _ = K^4*(Tp*P^2*A/D) := by dsimp [Tp]; ring
      _ ≤ K^4*(6*B) := by gcongr
      _ ≤ 6*K^4*(T*x^3+T*x*z/W+T*y^2/W) := by
        simpa only [mul_assoc,mul_comm,mul_left_comm] using
          mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ 6*K^4)
  · calc
      T^2*(x+y)^4/D ≤ T^2*(K^2*P)^4/D := by gcongr
      _ = K^4*(Tp^2*P^4/D) := by dsimp [Tp]; ring
      _ ≤ K^4*(16*B) := by gcongr
      _ ≤ 16*K^4*(T*x^3+T*x*z/W+T*y^2/W) := by
        simpa only [mul_assoc,mul_comm,mul_left_comm] using
          mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ 16*K^4)
  · calc
      (x+y)^3 ≤ (K^2*P)^3 := by gcongr
      _ = K^6*P^3 := by ring
      _ ≤ K^6*(4*C) := by gcongr
      _ ≤ 4*K^6*(x^3+y/W^2+x*z/W) := by
        simpa only [mul_assoc,mul_comm,mul_left_comm] using
          mul_le_mul_of_nonneg_left hC (by positivity : 0 ≤ 4*K^6)
  · calc
      T*(x+y)^2*(x^2+y/W)/D ≤ T*(K^2*P)^2*(K^4*Q)/D := by gcongr
      _ = K^6*(Tp*P^2*Q/D) := by dsimp [Tp]; ring
      _ ≤ K^6*(6*C) := by gcongr
      _ ≤ 6*K^6*(x^3+y/W^2+x*z/W) := by
        simpa only [mul_assoc,mul_comm,mul_left_comm] using
          mul_le_mul_of_nonneg_left hC (by positivity : 0 ≤ 6*K^6)
  · calc
      T*(x+y)^3*(T*x^2+T*x*z+T*y^2)/D^2 ≤ T*(K^2*P)^3*(K^2*A)/D^2 := by gcongr
      _ = K^6*(Tp*P^3*A/D^2) := by dsimp [Tp]; ring
      _ ≤ K^6*(20*C) := by gcongr
      _ ≤ 20*K^6*(x^3+y/W^2+x*z/W) := by
        simpa only [mul_assoc,mul_comm,mul_left_comm] using
          mul_le_mul_of_nonneg_left hC (by positivity : 0 ≤ 20*K^6)
  · calc
      T^2*(x+y)^5/D^2 ≤ T^2*(K^2*P)^5/D^2 := by gcongr
      _ = K^6*(Tp^2*P^5/D^2) := by dsimp [Tp]; ring
      _ ≤ K^6*(24*C) := by gcongr
      _ ≤ 24*K^6*(x^3+y/W^2+x*z/W) := by
        simpa only [mul_assoc,mul_comm,mul_left_comm] using
          mul_le_mul_of_nonneg_left hC (by positivity : 0 ≤ 24*K^6)
  · calc
      T*(x+y)^2*(x+z)/D ≤ T*(K^2*P)^2*(K^2*(xp+z))/D := by gcongr
      _ = K^4*(Tp*P^2*(xp+z)/D) := by dsimp [Tp]; ring
      _ ≤ K^4*(6*(xp^2+z/W)) := by gcongr
      _ ≤ 6*K^4*(x^2+z/W) := by
        simpa only [mul_assoc,mul_comm,mul_left_comm] using
          mul_le_mul_of_nonneg_left hL2 (by positivity : 0 ≤ 6*K^4)

end CriticalCollapse.RrChainC
