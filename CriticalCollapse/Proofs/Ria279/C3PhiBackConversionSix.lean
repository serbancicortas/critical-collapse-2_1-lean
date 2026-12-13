module

public import CriticalCollapse.Proofs.Ria279.C3PhiGWeightsFive

@[expose] public section
namespace CriticalCollapse.Ria279

/-- Graph node RIB-C3PHI, back-conversion in B23b (RI-GAPS-B
L322–325): the weighted third-jet bound and both scalar minima imply
the unweighted third scalar estimate with the exact T2 weight. -/
theorem ribC3phi_backConversion6 {S U V X Z CF CA CW J C3
    f fv fvv fvvv rv rvv rvvv wvvv : ℝ}
    (hS : 0 < S) (hU : 0 < U) (hV : 0 < V) (hVU : V ≤ U)
    (hSU : S^2 ≤ U) (hX : 0 ≤ X) (hZ : 0 ≤ Z)
    (hZT : Z ≤ X/V) (hsmall1 : S^4*X ≤ 1) (hsmall2 : S^2*U*Z*V ≤ 1)
    (hCF : 0 ≤ CF) (hCA : 0 ≤ CA) (_hCW : 0 ≤ CW) (hJ : 0 ≤ J) (hC3 : 0 ≤ C3)
    (hf1 : |f| ≤ CF*S^6*Z) (hf2 : |f| ≤ CF*S^4*Z*V)
    (hfv : |fv| ≤ CA*S^4*Z) (hfvv : |fvv| ≤ CA*S^2*X/V)
    (hrv : |rv| ≤ 1) (hrvv : |rvv| ≤ J*S^2*X*U/V)
    (hrvvv : |rvvv| ≤ C3*X*(U/V)^2)
    (hw : |wvvv| ≤ CW*S*X*U/V^2)
    (he : wvvv = S*fvvv+(3*rv/(2*S))*fvv+
      3*(rvv/(2*S)-rv^2/(4*S^3))*fv+
      f*(rvvv/(2*S)-3*rv*rvv/(4*S^3)+3*rv^3/(8*S^5))) :
    |fvvv| ≤ (CW+3*CA+2*J*CA+CF*C3+CF*J+CF)*X*U/V^2 := by
  obtain ⟨hT,hZZ,hsm,_,_,_,_⟩ :=
    ribC3phi_PG2weights5 hS hU hV hVU hSU hX hZ hZT hsmall1 hsmall2
  let T := X*U/V^2
  have hT0 : 0 ≤ T := by positivity
  have b1 : |wvvv/S| ≤ CW*T := by
    rw [abs_div,abs_of_pos hS]
    calc
      _ ≤ (CW*S*X*U/V^2)/S := div_le_div_of_nonneg_right hw hS.le
      _ = _ := by dsimp only [T]; field_simp
  have b2 : |rv*fvv/S^2| ≤ CA*T := by
    norm_num only [abs_div,abs_mul,abs_pow,abs_of_pos hS]
    calc
      _ ≤ 1*(CA*S^2*X/V)/S^2 := by gcongr
      _ = CA*(X/V) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hT hCA
  have b3 : |rvv*fv/S^2| ≤ (J*CA)*T := by
    norm_num only [abs_div,abs_mul,abs_pow,abs_of_pos hS]
    calc
      _ ≤ (J*S^2*X*U/V)*(CA*S^4*Z)/S^2 := by gcongr
      _ = ((J*CA)*T)*(S^4*Z*V) := by dsimp only [T]; field_simp
      _ ≤ ((J*CA)*T)*1 := by gcongr
      _ = _ := mul_one _
  have b4 : |rv^2*fv/S^4| ≤ CA*T := by
    norm_num only [abs_div,abs_mul,abs_pow,abs_of_pos hS]
    calc
      _ ≤ 1^2*(CA*S^4*Z)/S^4 := by gcongr
      _ = CA*Z := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hZZ hCA
  have b5 : |f*rvvv/S^2| ≤ (CF*C3)*T := by
    norm_num only [abs_div,abs_mul,abs_pow,abs_of_pos hS]
    calc
      _ ≤ (CF*S^4*Z*V)*(C3*X*(U/V)^2)/S^2 := by gcongr
      _ = ((CF*C3)*T)*(S^2*U*Z*V) := by dsimp only [T]; field_simp
      _ ≤ ((CF*C3)*T)*1 := by gcongr
      _ = _ := mul_one _
  have b6 : |f*rv*rvv/S^4| ≤ (CF*J)*T := by
    norm_num only [abs_div,abs_mul,abs_pow,abs_of_pos hS]
    calc
      _ ≤ (CF*S^6*Z)*1*(J*S^2*X*U/V)/S^4 := by gcongr
      _ = ((CF*J)*T)*(S^4*Z*V) := by dsimp only [T]; field_simp
      _ ≤ ((CF*J)*T)*1 := by gcongr
      _ = _ := mul_one _
  have b7 : |f*rv^3/S^6| ≤ CF*T := by
    norm_num only [abs_div,abs_mul,abs_pow,abs_of_pos hS]
    calc
      _ ≤ (CF*S^6*Z)*1^3/S^6 := by gcongr
      _ = CF*Z := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hZZ hCF
  have ee : fvvv = wvvv/S-(3/2)*(rv*fvv/S^2)-(3/2)*(rvv*fv/S^2)+
      (3/4)*(rv^2*fv/S^4)-(1/2)*(f*rvvv/S^2)+(3/4)*(f*rv*rvv/S^4)-(3/8)*(f*rv^3/S^6) := by
    rw [he]
    field_simp
    ring
  have e1 := abs_sub (wvvv/S-(3/2)*(rv*fvv/S^2)-(3/2)*(rvv*fv/S^2)+(3/4)*(rv^2*fv/S^4)-(1/2)*(f*rvvv/S^2)+(3/4)*(f*rv*rvv/S^4)) ((3/8)*(f*rv^3/S^6))
  have e2 := abs_add_le (wvvv/S-(3/2)*(rv*fvv/S^2)-(3/2)*(rvv*fv/S^2)+(3/4)*(rv^2*fv/S^4)-(1/2)*(f*rvvv/S^2)) ((3/4)*(f*rv*rvv/S^4))
  have e3 := abs_sub (wvvv/S-(3/2)*(rv*fvv/S^2)-(3/2)*(rvv*fv/S^2)+(3/4)*(rv^2*fv/S^4)) ((1/2)*(f*rvvv/S^2))
  have e4 := abs_add_le (wvvv/S-(3/2)*(rv*fvv/S^2)-(3/2)*(rvv*fv/S^2)) ((3/4)*(rv^2*fv/S^4))
  have e5 := abs_sub (wvvv/S-(3/2)*(rv*fvv/S^2)) ((3/2)*(rvv*fv/S^2))
  have e6 := abs_sub (wvvv/S) ((3/2)*(rv*fvv/S^2))
  rw [← ee] at e1
  norm_num only [abs_mul,abs_div] at e1 e2 e3 e4 e5 e6 b1 b2 b3 b4 b5 b6 b7
  have hn1 : 0 ≤ CA*T := by positivity
  have hn2 : 0 ≤ J*CA*T := by positivity
  have hn3 : 0 ≤ CF*C3*T := by positivity
  have hn4 : 0 ≤ CF*J*T := by positivity
  have hn5 : 0 ≤ CF*T := by positivity
  calc
    _ ≤ (CW+3*CA+2*J*CA+CF*C3+CF*J+CF)*T := by
      nlinarith only [e1,e2,e3,e4,e5,e6,b1,b2,b3,b4,b5,b6,b7,hn1,hn2,hn3,hn4,hn5]
    _ = _ := by dsimp only [T]; ring

end CriticalCollapse.Ria279
