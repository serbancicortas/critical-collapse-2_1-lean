module

public import CriticalCollapse.Proofs.Ria279.C3PhiGWeightsFive

@[expose] public section
namespace CriticalCollapse.Ria279

/-- Graph node RIB-C3PHI, P-G2 first group (RI-GAPS-B L260,
L283–287): all four terms of V²(F/(2 sqrt(r))) have the required
r^(-1/2) T2 weight. The F2, E5 and E0 inputs are explicit. -/
theorem ribC3phi_G1_bound5 {S U V X Z C0 C1 C2 CR F Fv Fvv rv rvv G1 : ℝ}
    (hS : 0 < S) (hU : 0 < U) (hV : 0 < V) (hVU : V ≤ U)
    (hSU : S^2 ≤ U) (hX : 0 ≤ X) (hZ : 0 ≤ Z)
    (hZT : Z ≤ X/V) (hsmall1 : S^4*X ≤ 1) (hsmall2 : S^2*U*Z*V ≤ 1)
    (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hCR : 0 ≤ CR)
    (hF : |F| ≤ C0*S^4*Z) (hFv : |Fv| ≤ C1*S^2*X/V)
    (hFvv : |Fvv| ≤ C2*X*U/V^2) (hrv : |rv| ≤ 1)
    (hrvv : |rvv| ≤ CR*S^2*X*U/V)
    (he : G1 = Fvv/(2*S)-Fv*rv/(2*S^3)+F*(3*rv^2/(8*S^5)-rvv/(4*S^3))) :
    |G1| ≤ (C2+C1+C0+C0*CR)*X*U/(S*V^2) := by
  obtain ⟨hT,hZZ,hsm,_hsm4,_hsm5,_hsm6,_hsm7⟩ :=
    ribC3phi_PG2weights5 hS hU hV hVU hSU hX hZ hZT hsmall1 hsmall2
  have hSn := hS.ne'
  have b1 : |Fvv/S| ≤ C2*X*U/(S*V^2) := by
    rw [abs_div,abs_of_pos hS]
    calc
      _ ≤ (C2*X*U/V^2)/S := div_le_div_of_nonneg_right hFvv hS.le
      _ = _ := by ring
  have b2 : |Fv*rv/S^3| ≤ C1*X*U/(S*V^2) := by
    norm_num only [abs_div,abs_mul,abs_pow,abs_of_pos hS]
    calc
      _ ≤ (C1*S^2*X/V)*1/S^3 := by gcongr
      _ = (C1/S)*(X/V) := by field_simp
      _ ≤ (C1/S)*(X*U/V^2) := mul_le_mul_of_nonneg_left hT (by positivity)
      _ = _ := by ring
  have b3 : |F*rv^2/S^5| ≤ C0*X*U/(S*V^2) := by
    norm_num only [abs_div,abs_mul,abs_pow,abs_of_pos hS]
    calc
      _ ≤ (C0*S^4*Z)*1^2/S^5 := by gcongr
      _ = (C0/S)*Z := by field_simp
      _ ≤ (C0/S)*(X*U/V^2) := mul_le_mul_of_nonneg_left hZZ (by positivity)
      _ = _ := by ring
  have b4 : |F*rvv/S^3| ≤ (C0*CR)*X*U/(S*V^2) := by
    norm_num only [abs_div,abs_mul,abs_pow,abs_of_pos hS]
    calc
      _ ≤ (C0*S^4*Z)*(CR*S^2*X*U/V)/S^3 := by gcongr
      _ = ((C0*CR)*X*U/(S*V^2))*(S^4*Z*V) := by field_simp
      _ ≤ ((C0*CR)*X*U/(S*V^2))*1 := mul_le_mul_of_nonneg_left hsm (by positivity)
      _ = _ := mul_one _
  have hs : |G1| ≤ |Fvv/S|/2+|Fv*rv/S^3|/2+3*|F*rv^2/S^5|/8+|F*rvv/S^3|/4 := by
    rw [he]
    have ee : Fvv/(2*S)-Fv*rv/(2*S^3)+F*(3*rv^2/(8*S^5)-rvv/(4*S^3)) =
      (Fvv/S)/2-(Fv*rv/S^3)/2+3*(F*rv^2/S^5)/8-(F*rvv/S^3)/4 := by ring
    rw [ee]
    have e1 := abs_sub ((Fvv/S)/2-(Fv*rv/S^3)/2+3*(F*rv^2/S^5)/8) ((F*rvv/S^3)/4)
    have e2 := abs_add_le ((Fvv/S)/2-(Fv*rv/S^3)/2) (3*(F*rv^2/S^5)/8)
    have e3 := abs_sub ((Fvv/S)/2) ((Fv*rv/S^3)/2)
    norm_num only [abs_div,abs_mul] at e1 e2 e3 ⊢
    linarith only [e1,e2,e3]
  have hn1 : 0 ≤ C2*X*U/(S*V^2) := by positivity
  have hn2 : 0 ≤ C1*X*U/(S*V^2) := by positivity
  have hn3 : 0 ≤ C0*X*U/(S*V^2) := by positivity
  have hn4 : 0 ≤ (C0*CR)*X*U/(S*V^2) := by positivity
  calc
    _ ≤ |Fvv/S|/2+|Fv*rv/S^3|/2+3*|F*rv^2/S^5|/8+|F*rvv/S^3|/4 := hs
    _ ≤ C2*X*U/(S*V^2)+C1*X*U/(S*V^2)+C0*X*U/(S*V^2)+(C0*CR)*X*U/(S*V^2) := by
      linarith only [b1,b2,b3,b4,hn1,hn2,hn3,hn4]
    _ = _ := by ring

end CriticalCollapse.Ria279
