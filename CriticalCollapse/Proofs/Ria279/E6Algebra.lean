module

public import CriticalCollapse.Proofs.Ria279.WeightedThirdFormula
public import CriticalCollapse.Proofs.Ria279.C2SecondAlgebra

@[expose] public section
namespace CriticalCollapse.Ria279

/-- Graph node C2PHI-MAIN, E6 (C2PHI-I L335–369): the lower
weighted product terms retain both scalar minima. -/
theorem c2phiMain_weightedThird_bound {S U V X Z A M J H t f a b ab rv ru ruv rvv ruvv W : ℝ}
    (hS : 0 < S) (hU : 0 ≤ U) (hV : 0 < V) (hX : 0 ≤ X) (hZ : 0 ≤ Z)
    (hA : 0 ≤ A) (hM : 0 ≤ M) (hJ : 0 ≤ J) (_hH : 0 ≤ H)
    (hZT : Z ≤ X/V) (hs1 : S^4*X ≤ 1) (hs2 : S^2*U*Z*V ≤ 1)
    (ht : |t| ≤ H*S*X/V)
    (hf1 : |f| ≤ A*S^6*Z) (hf2 : |f| ≤ A*S^4*Z*V)
    (ha : |a| ≤ A*S^4*Z) (hb1 : |b| ≤ A*S^4*Z)
    (hb2 : |b| ≤ A*S^2*Z*V) (hab : |ab| ≤ A*S^2*Z)
    (hrv : |rv| ≤ 1) (hru : |ru| ≤ 1)
    (hruv : |ruv| ≤ M*S^2*X) (hrvv : |rvv| ≤ J*S^2*X*U/V)
    (hruvv : |ruvv| ≤ J*X*U/V)
    (he : W = t+(ruv/S-rv*ru/(2*S^3))*a+(rv/S)*ab+
      (rvv/(2*S)-rv^2/(4*S^3))*b+
      f*(ruvv/(2*S)-rvv*ru/(4*S^3)-rv*ruv/(2*S^3)+3*rv^2*ru/(8*S^5))) :
    |W| ≤ (H+4*A+2*M*A+3*J*A)*S*X/V := by
  have hSn : S ≠ 0 := hS.ne'
  have small1 : S^4*X*Z ≤ X/V :=
    (mul_le_mul_of_nonneg_right hs1 hZ).trans (by simpa using hZT)
  have small2 : S^2*U*Z*X ≤ X/V := by
    apply (le_div_iff₀ hV).2
    have hh := mul_le_mul_of_nonneg_right hs2 hX
    nlinarith only [hh]
  have b1 : |ruv*a/S| ≤ M*A*S*X/V := by
    norm_num only [abs_div,abs_mul,abs_pow,abs_of_pos hS]
    calc
      _ ≤ (M*S^2*X)*(A*S^4*Z)/S := by gcongr
      _ = (M*A*S)*(S^4*X*Z) := by field_simp
      _ ≤ (M*A*S)*(X/V) := mul_le_mul_of_nonneg_left small1 (by positivity)
      _ ≤ _ := by
        have hh : 0 ≤ M*A*S*X/V := by positivity
        ring_nf at hh ⊢
        linarith only [hh]
  have b2 : |rv*ru*a/(2*S^3)| ≤ A*S*X/V := by
    norm_num only [abs_div,abs_mul,abs_pow,abs_of_pos hS]
    calc
      _ ≤ 1*1*(A*S^4*Z)/(2*S^3) := by gcongr
      _ = (A*S/2)*Z := by field_simp
      _ ≤ (A*S/2)*(X/V) := mul_le_mul_of_nonneg_left hZT (by positivity)
      _ ≤ _ := by
        have hh : 0 ≤ A*S*X/V := by positivity
        ring_nf at hh ⊢
        linarith only [hh]
  have b3 : |rv*ab/S| ≤ A*S*X/V := by
    norm_num only [abs_div,abs_mul,abs_pow,abs_of_pos hS]
    calc
      _ ≤ 1*(A*S^2*Z)/S := by gcongr
      _ = (A*S)*Z := by field_simp
      _ ≤ (A*S)*(X/V) := mul_le_mul_of_nonneg_left hZT (by positivity)
      _ ≤ _ := by
        have hh : 0 ≤ A*S*X/V := by positivity
        ring_nf at hh ⊢
        linarith only [hh]
  have b4 : |rvv*b/(2*S)| ≤ J*A*S*X/V := by
    norm_num only [abs_div,abs_mul,abs_pow,abs_of_pos hS]
    calc
      _ ≤ (J*S^2*X*U/V)*(A*S^2*Z*V)/(2*S) := by gcongr
      _ = (J*A*S/2)*(S^2*U*Z*X) := by field_simp
      _ ≤ (J*A*S/2)*(X/V) := mul_le_mul_of_nonneg_left small2 (by positivity)
      _ ≤ _ := by
        have hh : 0 ≤ J*A*S*X/V := by positivity
        ring_nf at hh ⊢
        linarith only [hh]
  have b5 : |rv^2*b/(4*S^3)| ≤ A*S*X/V := by
    norm_num only [abs_div,abs_mul,abs_pow,abs_of_pos hS]
    calc
      _ ≤ 1^2*(A*S^4*Z)/(4*S^3) := by gcongr
      _ = (A*S/4)*Z := by field_simp
      _ ≤ (A*S/4)*(X/V) := mul_le_mul_of_nonneg_left hZT (by positivity)
      _ ≤ _ := by
        have hh : 0 ≤ A*S*X/V := by positivity
        ring_nf at hh ⊢
        linarith only [hh]
  have b6 : |f*ruvv/(2*S)| ≤ J*A*S*X/V := by
    norm_num only [abs_div,abs_mul,abs_pow,abs_of_pos hS]
    calc
      _ ≤ (A*S^4*Z*V)*(J*X*U/V)/(2*S) := by gcongr
      _ = (J*A*S/2)*(S^2*U*Z*X) := by field_simp
      _ ≤ (J*A*S/2)*(X/V) := mul_le_mul_of_nonneg_left small2 (by positivity)
      _ ≤ _ := by
        have hh : 0 ≤ J*A*S*X/V := by positivity
        ring_nf at hh ⊢
        linarith only [hh]
  have b7 : |f*rvv*ru/(4*S^3)| ≤ J*A*S*X/V := by
    norm_num only [abs_div,abs_mul,abs_pow,abs_of_pos hS]
    calc
      _ ≤ (A*S^4*Z*V)*(J*S^2*X*U/V)*1/(4*S^3) := by gcongr
      _ = (J*A*S/4)*(S^2*U*Z*X) := by field_simp
      _ ≤ (J*A*S/4)*(X/V) := mul_le_mul_of_nonneg_left small2 (by positivity)
      _ ≤ _ := by
        have hh : 0 ≤ J*A*S*X/V := by positivity
        ring_nf at hh ⊢
        linarith only [hh]
  have b8 : |f*rv*ruv/(2*S^3)| ≤ M*A*S*X/V := by
    norm_num only [abs_div,abs_mul,abs_pow,abs_of_pos hS]
    calc
      _ ≤ (A*S^6*Z)*1*(M*S^2*X)/(2*S^3) := by gcongr
      _ = (M*A*S/2)*(S^4*X*Z) := by field_simp
      _ ≤ (M*A*S/2)*(X/V) := mul_le_mul_of_nonneg_left small1 (by positivity)
      _ ≤ _ := by
        have hh : 0 ≤ M*A*S*X/V := by positivity
        ring_nf at hh ⊢
        linarith only [hh]
  have b9 : |3*f*rv^2*ru/(8*S^5)| ≤ A*S*X/V := by
    norm_num only [abs_div,abs_mul,abs_pow,abs_of_pos hS]
    calc
      _ ≤ 3*(A*S^6*Z)*1^2*1/(8*S^5) := by gcongr
      _ = (3*A*S/8)*Z := by field_simp
      _ ≤ (3*A*S/8)*(X/V) := mul_le_mul_of_nonneg_left hZT (by positivity)
      _ ≤ _ := by
        have hh : 0 ≤ A*S*X/V := by positivity
        ring_nf at hh ⊢
        linarith only [hh]
  have ee : W = t+ruv*a/S-rv*ru*a/(2*S^3)+rv*ab/S+rvv*b/(2*S)-
      rv^2*b/(4*S^3)+f*ruvv/(2*S)-f*rvv*ru/(4*S^3)-f*rv*ruv/(2*S^3)+
      3*f*rv^2*ru/(8*S^5) := by rw [he]; ring
  rw [ee]
  calc
    _ ≤ |t|+|ruv*a/S|+|rv*ru*a/(2*S^3)|+|rv*ab/S|+|rvv*b/(2*S)|+
        |rv^2*b/(4*S^3)|+|f*ruvv/(2*S)|+|f*rvv*ru/(4*S^3)|+
        |f*rv*ruv/(2*S^3)|+|3*f*rv^2*ru/(8*S^5)| := by
      repeat' first | exact le_rfl | (apply (abs_sub _ _).trans; apply add_le_add) | (apply (abs_add_le _ _).trans; apply add_le_add)
    _ ≤ H*S*X/V+M*A*S*X/V+A*S*X/V+A*S*X/V+J*A*S*X/V+
        A*S*X/V+J*A*S*X/V+J*A*S*X/V+M*A*S*X/V+A*S*X/V :=
      add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
        (add_le_add (add_le_add (add_le_add ht b1) b2) b3) b4) b5) b6) b7) b8) b9
    _ = _ := by ring

end CriticalCollapse.Ria279
