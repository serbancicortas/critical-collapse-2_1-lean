module

public import CriticalCollapse.Proofs.Ria279.F2AlgebraFive

@[expose] public section
namespace CriticalCollapse.Ria279

/-- Graph node RIB-C3PHI, third scalar transport numerator
(RI-GAPS-B L306–323): the twice commuted scalar wave terms all have
the T2 weight. The non-improved incoming scalar bound is retained. -/
theorem ribC3phi_numerator_bound {R U V X G T CF CB CR CU CA CJ C3
    Fvv rv fuvv rvv fuv ruv fvv ruvv fv rvvv fu N : ℝ}
    (hR : 0 ≤ R) (hU : 0 < U) (hV : 0 < V) (hVU : V ≤ U) (hRU : R ≤ U)
    (hX : 0 ≤ X) (hG : 0 ≤ G) (hGV : G ≤ 1/V)
    (hT : 0 ≤ T) (_hCF : 0 ≤ CF) (hCB : 0 ≤ CB) (hCR : 0 ≤ CR)
    (hCU : 0 ≤ CU) (hCA : 0 ≤ CA) (hCJ : 0 ≤ CJ) (hC3 : 0 ≤ C3)
    (hsmallR : R^2*X ≤ 1) (hsmallU : U^2*X ≤ 1)
    (hF : |Fvv| ≤ CF*X*U/V^2) (hrv : |rv| ≤ 1)
    (hfuvv : |fuvv| ≤ CB*X/V) (hrvv : |rvv| ≤ CR*R*X*U/V)
    (hfuv : |fuv| ≤ T*R*X*G) (hruv : |ruv| ≤ CU*R*X)
    (hfvv : |fvv| ≤ CA*R*X/V) (hruvv : |ruvv| ≤ CJ*X*U/V)
    (hfv : |fv| ≤ T*R^2*X*G) (hrvvv : |rvvv| ≤ C3*X*(U/V)^2)
    (hfu : |fu| ≤ T*R*X*G*V)
    (he : N = Fvv-5*rv*fuvv-4*rvv*fuv-2*ruv*fvv-ruvv*fv-rvvv*fu) :
    |N| ≤ (CF+5*CB+4*CR*T+2*CU*CA+CJ*T+C3*T)*X*U/V^2 := by
  have hx : 1 ≤ U/V := (one_le_div hV).2 hVU
  have hRXG : R^2*X*G ≤ 1/V := by
    calc
      _ ≤ 1*G := mul_le_mul_of_nonneg_right hsmallR hG
      _ ≤ _ := by simpa only [one_mul] using hGV
  have hRUX : R*U*X ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_right hRU (mul_nonneg hU.le hX)
    nlinarith only [hh,hsmallU]
  have hRUXG : R*U*X*G ≤ 1/V := by
    calc
      _ ≤ 1*G := mul_le_mul_of_nonneg_right hRUX hG
      _ ≤ _ := by simpa only [one_mul] using hGV
  have b1 : |rv*fuvv| ≤ CB*X*U/V^2 := by
    rw [abs_mul]
    calc
      _ ≤ 1*(CB*X/V) := mul_le_mul hrv hfuvv (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
      _ = CB*X/V := one_mul _
      _ ≤ (CB*X/V)*(U/V) := le_mul_of_one_le_right (by positivity) hx
      _ = _ := by ring
  have b2 : |rvv*fuv| ≤ CR*T*X*U/V^2 := by
    rw [abs_mul]
    calc
      _ ≤ (CR*R*X*U/V)*(T*R*X*G) := by gcongr
      _ = (CR*T*X*U/V)*(R^2*X*G) := by ring
      _ ≤ (CR*T*X*U/V)*(1/V) := by gcongr
      _ = _ := by ring
  have b3 : |ruv*fvv| ≤ CU*CA*X*U/V^2 := by
    rw [abs_mul]
    calc
      _ ≤ (CU*R*X)*(CA*R*X/V) := by gcongr
      _ = (CU*CA*X/V)*(R^2*X) := by ring
      _ ≤ (CU*CA*X/V)*1 := by gcongr
      _ ≤ (CU*CA*X/V)*(U/V) := by gcongr
      _ = _ := by ring
  have b4 : |ruvv*fv| ≤ CJ*T*X*U/V^2 := by
    rw [abs_mul]
    calc
      _ ≤ (CJ*X*U/V)*(T*R^2*X*G) := by gcongr
      _ = (CJ*T*X*U/V)*(R^2*X*G) := by ring
      _ ≤ (CJ*T*X*U/V)*(1/V) := by gcongr
      _ = _ := by ring
  have b5 : |rvvv*fu| ≤ C3*T*X*U/V^2 := by
    rw [abs_mul]
    calc
      _ ≤ (C3*X*(U/V)^2)*(T*R*X*G*V) := by gcongr
      _ = (C3*T*X*U/V)*(R*U*X*G) := by field_simp
      _ ≤ (C3*T*X*U/V)*(1/V) := by gcongr
      _ = _ := by ring
  have hsum : |N| ≤ |Fvv|+5*|rv*fuvv|+4*|rvv*fuv|+2*|ruv*fvv|+|ruvv*fv|+|rvvv*fu| := by
    rw [he]
    have h1 := abs_sub (Fvv-5*rv*fuvv-4*rvv*fuv-2*ruv*fvv-ruvv*fv) (rvvv*fu)
    have h2 := abs_sub (Fvv-5*rv*fuvv-4*rvv*fuv-2*ruv*fvv) (ruvv*fv)
    have h3 := abs_sub (Fvv-5*rv*fuvv-4*rvv*fuv) (2*ruv*fvv)
    have h4 := abs_sub (Fvv-5*rv*fuvv) (4*rvv*fuv)
    have h5 := abs_sub Fvv (5*rv*fuvv)
    rw [show (2:ℝ)*ruv*fvv = 2*(ruv*fvv) by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at h3
    rw [show (4:ℝ)*rvv*fuv = 4*(rvv*fuv) by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)] at h4
    rw [show (5:ℝ)*rv*fuvv = 5*(rv*fuvv) by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<5)] at h5
    simp only [mul_assoc] at h1 h2 h3 h4 h5 ⊢
    linarith only [h1,h2,h3,h4,h5]
  have hm := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hF
    (mul_le_mul_of_nonneg_left b1 (by norm_num : (0:ℝ)≤5)))
    (mul_le_mul_of_nonneg_left b2 (by norm_num : (0:ℝ)≤4)))
    (mul_le_mul_of_nonneg_left b3 (by norm_num : (0:ℝ)≤2))) b4) b5
  exact hsum.trans (by convert hm using 1; ring)

end CriticalCollapse.Ria279
