module

public import CriticalCollapse.Proofs.Ria279.C3PhiGWeightsFive

@[expose] public section
namespace CriticalCollapse.Ria279

/-- Graph node RIB-C3PHI, P-G2 third group (RI-GAPS-B L262–264,
L296–303): both scalar minima control V²(-phi-tilde H/4), including
H's most singular r^(-7/2) term and its X^(c²+2) term. -/
theorem ribC3phi_G3_bound5 {S U V X Z CF CA CH0 CH1 CH2 f fv fvv H Hv Hvv G3 : ℝ}
    (hS : 0 < S) (hU : 0 < U) (hV : 0 < V) (hVU : V ≤ U)
    (hSU : S^2 ≤ U) (hX : 0 ≤ X) (hZ : 0 ≤ Z)
    (hZT : Z ≤ X/V) (hsmall1 : S^4*X ≤ 1) (hsmall2 : S^2*U*Z*V ≤ 1)
    (hCF : 0 ≤ CF) (hCA : 0 ≤ CA) (hCH0 : 0 ≤ CH0) (hCH1 : 0 ≤ CH1) (hCH2 : 0 ≤ CH2)
    (hf1 : |f| ≤ CF*S^6*Z) (hf2 : |f| ≤ CF*S^4*Z*V)
    (hfv : |fv| ≤ CA*S^4*Z) (hfvv : |fvv| ≤ CA*S^2*X/V)
    (hH : |H| ≤ CH0/S^3) (hHv : |Hv| ≤ CH1*(1/S^5+X*U/(S*V)))
    (hHvv : |Hvv| ≤ CH2*(1/S^7+X*(U/V)^2/S^3))
    (he : G3 = -(fvv*H+2*fv*Hv+f*Hvv)/4) :
    |G3| ≤ (CA*CH0+4*CA*CH1+2*CF*CH2)*X*U/(S*V^2) := by
  obtain ⟨hT,hZZ,hsm,_hsm4,_hsm5,_hsm6,_hsm7⟩ :=
    ribC3phi_PG2weights5 hS hU hV hVU hSU hX hZ hZT hsmall1 hsmall2
  let K := X*U/(S*V^2)
  have hK : 0 ≤ K := by positivity
  have hZS : Z/S ≤ K := by
    calc
      _ ≤ (X*U/V^2)/S := div_le_div_of_nonneg_right hZZ hS.le
      _ = _ := by dsimp only [K]; ring
  have b1 : |fvv*H| ≤ (CA*CH0)*K := by
    rw [abs_mul]
    calc
      _ ≤ (CA*S^2*X/V)*(CH0/S^3) := by gcongr
      _ = (CA*CH0)*(X/(S*V)) := by field_simp
      _ ≤ (CA*CH0)*K := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hCA hCH0)
        calc
          _ = (X/V)/S := by ring
          _ ≤ (X*U/V^2)/S := div_le_div_of_nonneg_right hT hS.le
          _ = K := by dsimp only [K]; ring
  have b2 : |fv*Hv| ≤ (2*CA*CH1)*K := by
    rw [abs_mul]
    calc
      _ ≤ (CA*S^4*Z)*(CH1*(1/S^5+X*U/(S*V))) := by gcongr
      _ = (CA*CH1)*(Z/S+K*(S^4*Z*V)) := by dsimp only [K]; field_simp
      _ ≤ (CA*CH1)*(K+K*1) := by gcongr
      _ = _ := by ring
  have b3 : |f*Hvv| ≤ (2*CF*CH2)*K := by
    rw [abs_mul]
    calc
      _ ≤ |f| * (CH2*(1/S^7+X*(U/V)^2/S^3)) := by gcongr
      _ = (CH2/S^7) * |f|+(CH2*X*(U/V)^2/S^3) * |f| := by ring
      _ ≤ (CH2/S^7)*(CF*S^6*Z)+(CH2*X*(U/V)^2/S^3)*(CF*S^4*Z*V) := by gcongr
      _ = (CF*CH2)*(Z/S+K*(S^2*U*Z*V)) := by dsimp only [K]; field_simp
      _ ≤ (CF*CH2)*(K+K*1) := by gcongr
      _ = _ := by ring
  have hs : |G3| ≤ (|fvv*H|+2*|fv*Hv|+|f*Hvv|)/4 := by
    rw [he,abs_div,abs_neg]
    norm_num only []
    have e1 := abs_add_le (fvv*H+2*fv*Hv) (f*Hvv)
    have e2 := abs_add_le (fvv*H) (2*fv*Hv)
    rw [show (2:ℝ)*fv*Hv = 2*(fv*Hv) by ring,abs_mul] at e2
    norm_num only [abs_mul] at e1 e2 ⊢
    simp only [mul_assoc] at e1 e2 ⊢
    linarith only [e1,e2]
  have hn : 0 ≤ (CA*CH0+4*CA*CH1+2*CF*CH2)*K := by positivity
  calc
    _ ≤ (|fvv*H|+2*|fv*Hv|+|f*Hvv|)/4 := hs
    _ ≤ (CA*CH0+4*CA*CH1+2*CF*CH2)*K := by linarith only [b1,b2,b3,hn]
    _ = _ := by dsimp only [K]; ring

end CriticalCollapse.Ria279
