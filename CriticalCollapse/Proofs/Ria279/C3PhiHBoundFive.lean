module

public import CriticalCollapse.Proofs.Ria279.C3PhiHSecondFive

@[expose] public section
namespace CriticalCollapse.Ria279

/-- Graph node RIB-C3PHI, P-G2 auxiliary H (RI-GAPS-B L270–275):
the exact second H derivative has only the two advertised weights,
r^(-7/2) and r^(-3/2) X^(c²+2). -/
theorem ribC3phi_H_second_bound5 {S U V X M J C3 ru rv ruv rvv ruvv rvvv Hvv : ℝ}
    (hS : 0 < S) (hU : 0 < U) (hV : 0 < V) (hVU : V ≤ U)
    (hX : 0 ≤ X) (hM : 0 ≤ M) (hJ : 0 ≤ J) (hC3 : 0 ≤ C3)
    (hsmall : S^4*X ≤ 1)
    (hru : |ru| ≤ 1) (hrv : |rv| ≤ 1)
    (hruv : |ruv| ≤ M*S^2*X) (hrvv : |rvv| ≤ J*S^2*X*U/V)
    (hruvv : |ruvv| ≤ J*X*U/V) (hrvvv : |rvvv| ≤ C3*X*(U/V)^2)
    (he : Hvv = (ruvv*rv+2*ruv*rvv+ru*rvvv)/S^3-
      3*ruv*rv^2/S^5-9*ru*rv*rvv/(2*S^5)+15*ru*rv^3/(4*S^7)) :
    |Hvv| ≤ (6*J+2*M*J+C3+3*M+4)*(1/S^7+X*(U/V)^2/S^3) := by
  let Y := X*(U/V)^2/S^3
  have hY : 0 ≤ Y := by positivity
  have hscale : 1 ≤ U/V := (one_le_div hV).2 hVU
  have hscale2 : 1 ≤ (U/V)^2 := by nlinarith only [hscale]
  have hT : X*U/(S^3*V) ≤ Y := by
    calc
      _ = (X/S^3)*(U/V) := by ring
      _ ≤ (X/S^3)*(U/V)^2 := by gcongr; nlinarith only [hscale]
      _ = _ := by dsimp only [Y]; ring
  have hT0 : X/S^3 ≤ Y := by
    calc
      _ ≤ (X/S^3)*(U/V)^2 := le_mul_of_one_le_right (by positivity) hscale2
      _ = _ := by dsimp only [Y]; ring
  have hs : S^4*X*V/U ≤ 1 := by
    calc
      _ = (S^4*X)*(V/U) := by ring
      _ ≤ 1*1 := mul_le_mul hsmall ((div_le_one hU).2 hVU) (by positivity) (by norm_num)
      _ = 1 := one_mul _
  have b1 : |ruvv*rv/S^3| ≤ J*Y := by
    norm_num only [abs_div,abs_mul,abs_pow,abs_of_pos hS]
    calc
      _ ≤ (J*X*U/V)*1/S^3 := by gcongr
      _ = J*(X*U/(S^3*V)) := by ring
      _ ≤ J*Y := mul_le_mul_of_nonneg_left hT hJ
  have b2 : |ruv*rvv/S^3| ≤ (M*J)*Y := by
    norm_num only [abs_div,abs_mul,abs_pow,abs_of_pos hS]
    calc
      _ ≤ (M*S^2*X)*(J*S^2*X*U/V)/S^3 := by gcongr
      _ = (M*J)*Y*(S^4*X*V/U) := by dsimp only [Y]; field_simp
      _ ≤ (M*J)*Y*1 := by gcongr
      _ = _ := mul_one _
  have b3 : |ru*rvvv/S^3| ≤ C3*Y := by
    norm_num only [abs_div,abs_mul,abs_pow,abs_of_pos hS]
    calc
      _ ≤ 1*(C3*X*(U/V)^2)/S^3 := by gcongr
      _ = _ := by dsimp only [Y]; ring
  have b4 : |ruv*rv^2/S^5| ≤ M*Y := by
    norm_num only [abs_div,abs_mul,abs_pow,abs_of_pos hS]
    calc
      _ ≤ (M*S^2*X)*1^2/S^5 := by gcongr
      _ = M*(X/S^3) := by field_simp
      _ ≤ M*Y := mul_le_mul_of_nonneg_left hT0 hM
  have b5 : |ru*rv*rvv/S^5| ≤ J*Y := by
    norm_num only [abs_div,abs_mul,abs_pow,abs_of_pos hS]
    calc
      _ ≤ 1*1*(J*S^2*X*U/V)/S^5 := by gcongr
      _ = J*(X*U/(S^3*V)) := by field_simp
      _ ≤ J*Y := mul_le_mul_of_nonneg_left hT hJ
  have b6 : |ru*rv^3/S^7| ≤ 1/S^7 := by
    norm_num only [abs_div,abs_mul,abs_pow,abs_of_pos hS]
    calc
      _ ≤ 1*1^3/S^7 := by gcongr
      _ = _ := by norm_num
  have hsum : |Hvv| ≤ |ruvv*rv/S^3|+2*|ruv*rvv/S^3|+|ru*rvvv/S^3|+
      3*|ruv*rv^2/S^5|+(9/2)*|ru*rv*rvv/S^5|+(15/4)*|ru*rv^3/S^7| := by
    rw [he]
    have ee : (ruvv*rv+2*ruv*rvv+ru*rvvv)/S^3-3*ruv*rv^2/S^5-9*ru*rv*rvv/(2*S^5)+15*ru*rv^3/(4*S^7) =
      ruvv*rv/S^3+2*(ruv*rvv/S^3)+ru*rvvv/S^3-3*(ruv*rv^2/S^5)-(9/2)*(ru*rv*rvv/S^5)+(15/4)*(ru*rv^3/S^7) := by ring
    rw [ee]
    have e1 := abs_add_le (ruvv*rv/S^3+2*(ruv*rvv/S^3)+ru*rvvv/S^3-3*(ruv*rv^2/S^5)-(9/2)*(ru*rv*rvv/S^5)) ((15/4)*(ru*rv^3/S^7))
    have e2 := abs_sub (ruvv*rv/S^3+2*(ruv*rvv/S^3)+ru*rvvv/S^3-3*(ruv*rv^2/S^5)) ((9/2)*(ru*rv*rvv/S^5))
    have e3 := abs_sub (ruvv*rv/S^3+2*(ruv*rvv/S^3)+ru*rvvv/S^3) (3*(ruv*rv^2/S^5))
    have e4 := abs_add_le (ruvv*rv/S^3+2*(ruv*rvv/S^3)) (ru*rvvv/S^3)
    have e5 := abs_add_le (ruvv*rv/S^3) (2*(ruv*rvv/S^3))
    norm_num only [abs_mul,abs_div] at e1 e2 e3 e4 e5 ⊢
    linarith only [e1,e2,e3,e4,e5]
  have hn : 0 ≤ 1/S^7 := by positivity
  have hJY : 0 ≤ J*Y := mul_nonneg hJ hY
  have hCoeff : 0 ≤ (6*J+2*M*J+C3+3*M)*(1/S^7) := by positivity
  have hh : |Hvv| ≤ (6*J+2*M*J+C3+3*M)*Y+4*(1/S^7) := by
    linarith only [hsum,b1,b2,b3,b4,b5,b6,hn,hJY]
  calc
    _ ≤ (6*J+2*M*J+C3+3*M)*Y+4*(1/S^7) := hh
    _ ≤ (6*J+2*M*J+C3+3*M+4)*(1/S^7+Y) := by
      nlinarith only [hCoeff,hY]
    _ = _ := rfl

end CriticalCollapse.Ria279
