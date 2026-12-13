module

public import CriticalCollapse.Proofs.Ria279.C3PhiHBoundFive

@[expose] public section
namespace CriticalCollapse.Ria279

/-- Graph node RIB-C3PHI, P-G2 H estimates (RI-GAPS-B L271–275):
the zeroth and first H bounds follow from the literal radius-jet inputs. -/
theorem ribC3phi_H_bounds6 {S U V X M J ru rv ruv rvv H Hv : ℝ}
    (hS : 0 < S) (hU : 0 < U) (hV : 0 < V) (hX : 0 ≤ X)
    (hM : 0 ≤ M) (hJ : 0 ≤ J) (hru : |ru| ≤ 1) (hrv : |rv| ≤ 1)
    (hruv : |ruv| ≤ M*S^2*X) (hrvv : |rvv| ≤ J*S^2*X*U/V)
    (e0 : H = ru*rv/S^3)
    (e1 : Hv = (ruv*rv+ru*rvv)/S^3-3*ru*rv^2/(2*S^5))
    (hVU : V ≤ U) :
    |H| ≤ 1/S^3 ∧ |Hv| ≤ (M+J+2)*(1/S^5+X*U/(S*V)) := by
  have hscale : 1 ≤ U/V := (one_le_div hV).2 hVU
  have hW : X/S ≤ X*U/(S*V) := by
    calc
      _ ≤ (X/S)*(U/V) := le_mul_of_one_le_right (by positivity) hscale
      _ = _ := by ring
  have b1 : |ruv*rv/S^3| ≤ M*(X*U/(S*V)) := by
    rw [abs_div,abs_mul,abs_pow,abs_of_pos hS]
    calc
      _ ≤ (M*S^2*X)*1/S^3 := by gcongr
      _ = M*(X/S) := by field_simp
      _ ≤ M*(X*U/(S*V)) := mul_le_mul_of_nonneg_left hW hM
  have b2 : |ru*rvv/S^3| ≤ J*(X*U/(S*V)) := by
    rw [abs_div,abs_mul,abs_pow,abs_of_pos hS]
    calc
      _ ≤ 1*(J*S^2*X*U/V)/S^3 := by gcongr
      _ = _ := by field_simp
  have b3 : |ru*rv^2/S^5| ≤ 1/S^5 := by
    rw [abs_div,abs_mul,abs_pow,abs_pow,abs_of_pos hS]
    calc
      _ ≤ 1*1^2/S^5 := by gcongr
      _ = _ := by norm_num
  constructor
  · rw [e0,abs_div,abs_mul,abs_pow,abs_of_pos hS]
    calc
      _ ≤ 1*1/S^3 := by gcongr
      _ = _ := by norm_num
  · have ee : Hv = ruv*rv/S^3+ru*rvv/S^3-(3/2)*(ru*rv^2/S^5) := by rw [e1]; ring
    have hs := (abs_sub (ruv*rv/S^3+ru*rvv/S^3) ((3/2)*(ru*rv^2/S^5))).trans
      (add_le_add (abs_add_le _ _) le_rfl)
    rw [← ee] at hs
    norm_num only [abs_mul,abs_div] at hs b1 b2 b3
    have hn1 : 0 ≤ 1/S^5 := by positivity
    have hn2 : 0 ≤ X*U/(S*V) := by positivity
    have hn3 : 0 ≤ (M+J)*(1/S^5) := by positivity
    nlinarith only [hs,b1,b2,b3,hn1,hn2,hn3]

end CriticalCollapse.Ria279
