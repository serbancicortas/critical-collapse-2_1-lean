module

public import CriticalCollapse.Proofs.Ria279.C3PhiGWeightsFive

@[expose] public section
namespace CriticalCollapse.Ria279

/-- Graph node RIB-C3PHI, P-G2 second group (RI-GAPS-B L261,
L288–295): the six product terms of V²(phi-tilde sqrt(r) Omega²).
Both scalar minima are retained in the second-sqrt term. -/
theorem ribC3phi_G2_bound5 {S U V X Z CF CA CO COV COVV CS
    f fv fvv O Ov Ovv Sv Svv G2 : ℝ}
    (hS : 0 < S) (hU : 0 < U) (hV : 0 < V) (hVU : V ≤ U)
    (hSU : S^2 ≤ U) (hX : 0 ≤ X) (hZ : 0 ≤ Z)
    (hZT : Z ≤ X/V) (hsmall1 : S^4*X ≤ 1) (hsmall2 : S^2*U*Z*V ≤ 1)
    (hCF : 0 ≤ CF) (hCA : 0 ≤ CA) (hCO : 0 ≤ CO)
    (hCOV : 0 ≤ COV) (hCOVV : 0 ≤ COVV) (hCS : 0 ≤ CS)
    (hf1 : |f| ≤ CF*S^6*Z) (hf2 : |f| ≤ CF*S^4*Z*V)
    (hfv : |fv| ≤ CA*S^4*Z) (hfvv : |fvv| ≤ CA*S^2*X/V)
    (hO : |O| ≤ CO*X) (hOv : |Ov| ≤ COV*X/V) (hOvv : |Ovv| ≤ COVV*X/V^2)
    (hSv : |Sv| ≤ 1/S) (hSvv : |Svv| ≤ CS*(S*X*U/V+1/S^3))
    (he : G2 = fvv*S*O+2*fv*Sv*O+2*fv*S*Ov+f*Svv*O+2*f*Sv*Ov+f*S*Ovv) :
    |G2| ≤ (3*CA*CO+2*CA*COV+2*CF*CS*CO+2*CF*COV+CF*COVV)*X*U/(S*V^2) := by
  obtain ⟨_hT,_hZZ,_hsm,hsm4,hsm5,hsm6,hsm7⟩ :=
    ribC3phi_PG2weights5 hS hU hV hVU hSU hX hZ hZT hsmall1 hsmall2
  let K := X*U/(S*V^2)
  have hK : 0 ≤ K := by positivity
  have b1 : |fvv*S*O| ≤ (CA*CO)*K := by
    norm_num only [abs_mul,abs_of_pos hS]
    calc
      _ ≤ (CA*S^2*X/V)*S*(CO*X) := by gcongr
      _ = (CA*CO)*K*(S^4*X*V/U) := by dsimp only [K]; field_simp
      _ ≤ (CA*CO)*K*1 := by gcongr
      _ = _ := mul_one _
  have b2 : |fv*Sv*O| ≤ (CA*CO)*K := by
    rw [abs_mul,abs_mul]
    calc
      _ ≤ (CA*S^4*Z)*(1/S)*(CO*X) := by gcongr
      _ = (CA*CO)*K*(S^4*Z*V^2/U) := by dsimp only [K]; field_simp
      _ ≤ (CA*CO)*K*1 := by gcongr
      _ = _ := mul_one _
  have b3 : |fv*S*Ov| ≤ (CA*COV)*K := by
    norm_num only [abs_mul,abs_of_pos hS]
    calc
      _ ≤ (CA*S^4*Z)*S*(COV*X/V) := by gcongr
      _ = (CA*COV)*K*(S^6*Z*V/U) := by dsimp only [K]; field_simp
      _ ≤ (CA*COV)*K*1 := by gcongr
      _ = _ := mul_one _
  have b4 : |f*Svv*O| ≤ (2*CF*CS*CO)*K := by
    rw [abs_mul,abs_mul]
    calc
      _ ≤ |f| * (CS*(S*X*U/V+1/S^3))*(CO*X) := by gcongr
      _ = (CO*CS*X)*((S*X*U/V) * |f|+(1/S^3) * |f|) := by ring
      _ ≤ (CO*CS*X)*((S*X*U/V)*(CF*S^4*Z*V)+(1/S^3)*(CF*S^6*Z)) := by gcongr
      _ = (CF*CS*CO)*K*(S^6*Z*X*V^2+S^4*Z*V^2/U) := by dsimp only [K]; field_simp
      _ ≤ (CF*CS*CO)*K*(1+1) := by gcongr
      _ = _ := by ring
  have b5 : |f*Sv*Ov| ≤ (CF*COV)*K := by
    rw [abs_mul,abs_mul]
    calc
      _ ≤ (CF*S^6*Z)*(1/S)*(COV*X/V) := by gcongr
      _ = (CF*COV)*K*(S^6*Z*V/U) := by dsimp only [K]; field_simp
      _ ≤ (CF*COV)*K*1 := by gcongr
      _ = _ := mul_one _
  have b6 : |f*S*Ovv| ≤ (CF*COVV)*K := by
    norm_num only [abs_mul,abs_of_pos hS]
    calc
      _ ≤ (CF*S^4*Z*V)*S*(COVV*X/V^2) := by gcongr
      _ = (CF*COVV)*K*(S^6*Z*V/U) := by dsimp only [K]; field_simp
      _ ≤ (CF*COVV)*K*1 := by gcongr
      _ = _ := mul_one _
  have hs : |G2| ≤ |fvv*S*O|+2*|fv*Sv*O|+2*|fv*S*Ov|+|f*Svv*O|+2*|f*Sv*Ov|+|f*S*Ovv| := by
    rw [he]
    have e1 := abs_add_le (fvv*S*O+2*fv*Sv*O+2*fv*S*Ov+f*Svv*O+2*f*Sv*Ov) (f*S*Ovv)
    have e2 := abs_add_le (fvv*S*O+2*fv*Sv*O+2*fv*S*Ov+f*Svv*O) (2*f*Sv*Ov)
    have e3 := abs_add_le (fvv*S*O+2*fv*Sv*O+2*fv*S*Ov) (f*Svv*O)
    have e4 := abs_add_le (fvv*S*O+2*fv*Sv*O) (2*fv*S*Ov)
    have e5 := abs_add_le (fvv*S*O) (2*fv*Sv*O)
    rw [show (2:ℝ)*f*Sv*Ov = 2*(f*Sv*Ov) by ring,abs_mul] at e2
    rw [show (2:ℝ)*fv*S*Ov = 2*(fv*S*Ov) by ring,abs_mul] at e4
    rw [show (2:ℝ)*fv*Sv*O = 2*(fv*Sv*O) by ring,abs_mul] at e5
    norm_num only [abs_mul] at e1 e2 e3 e4 e5 ⊢
    simp only [mul_assoc] at e1 e2 e3 e4 e5 ⊢
    linarith only [e1,e2,e3,e4,e5]
  have hm := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add b1
    (mul_le_mul_of_nonneg_left b2 (by norm_num : (0:ℝ) ≤ 2)))
    (mul_le_mul_of_nonneg_left b3 (by norm_num : (0:ℝ) ≤ 2))) b4)
    (mul_le_mul_of_nonneg_left b5 (by norm_num : (0:ℝ) ≤ 2))) b6
  exact hs.trans (by convert hm using 1; unfold K; ring)

end CriticalCollapse.Ria279
