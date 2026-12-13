module

public import CriticalCollapse.Proofs.Ria279.F2AlgebraFive

@[expose] public section
namespace CriticalCollapse.Ria279

/-- Graph node RIB-C3LAPSE, B24 (RI-GAPS-B L330–346): each of the
six scalar-product difference terms and the crude second lapse term
has the outgoing second wave-source weight X/|v|². -/
theorem ribC3lapse_pointwise {R U V X G T P P2 P3 CA CB C3 CO Λ
    fuvv b guvv fv fuv bv guv fvv fu bvv gu fvvv Ωvv Qvv : ℝ}
    (hR : 0 ≤ R) (hU : 0 < U) (hV : 0 < V) (hRU : R ≤ U)
    (hX : 0 ≤ X) (hG : 0 ≤ G) (hGV : G ≤ 1/V) (hG2 : U*V*G^2 = 1)
    (hT : 0 ≤ T) (hP : 0 ≤ P) (hP2 : 0 ≤ P2) (hP3 : 0 ≤ P3)
    (hCA : 0 ≤ CA) (hCB : 0 ≤ CB) (_hC3 : 0 ≤ C3) (_hCO : 0 ≤ CO)
    (hfuvv : |fuvv| ≤ CB*X/V) (hb : |b| ≤ P*G)
    (hguvv : |guvv| ≤ G/(U*V)) (hfv : |fv| ≤ T*R^2*X*G)
    (hfuv : |fuv| ≤ T*R*X*G) (hbv : |bv| ≤ P2*G/V)
    (hguv : |guv| ≤ G/U) (hfvv : |fvv| ≤ CA*R*X/V)
    (hfu : |fu| ≤ T*R*X*G*V) (hbvv : |bvv| ≤ P3*G/V^2)
    (hgu : |gu| ≤ 1/U) (hfvvv : |fvvv| ≤ C3*X*U/V^2)
    (hΩvv : |Ωvv| ≤ CO*X/V^2)
    (he : Qvv = -(fuvv*b+guvv*fv+2*fuv*bv+2*guv*fvv+fu*bvv+gu*fvvv)+(Λ/2)*Ωvv) :
    |Qvv| ≤ (CB*P+T+2*T*P2+2*CA+T*P3+C3+(|Λ|/2)*CO)*X/V^2 := by
  have hUG2 : U*G^2 = 1/V := by
    apply (eq_div_iff hV.ne').2
    nlinarith only [hG2]
  have hU2G2 : U^2*G^2 = U/V := by
    calc
      _ = U*(U*G^2) := by ring
      _ = _ := by rw [hUG2]; ring
  have hRG2 : R*G^2 ≤ 1/V := by
    simpa only [hUG2] using mul_le_mul_of_nonneg_right hRU (sq_nonneg G)
  have hR2G2 : R^2*G^2 ≤ U/V := by
    simpa only [hU2G2] using mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR hRU 2) (sq_nonneg G)
  have hRG : R*G ≤ U/V := by
    calc
      _ ≤ U*G := mul_le_mul_of_nonneg_right hRU hG
      _ ≤ U*(1/V) := mul_le_mul_of_nonneg_left hGV hU.le
      _ = _ := by ring
  have b1 : |fuvv*b| ≤ CB*P*X/V^2 := by
    rw [abs_mul]
    calc
      _ ≤ (CB*X/V)*(P*G) := by gcongr
      _ ≤ (CB*X/V)*(P*(1/V)) := by gcongr
      _ = _ := by ring
  have b2 : |guvv*fv| ≤ T*X/V^2 := by
    rw [abs_mul]
    calc
      _ ≤ (G/(U*V))*(T*R^2*X*G) := by gcongr
      _ = (T*X/(U*V))*(R^2*G^2) := by ring
      _ ≤ (T*X/(U*V))*(U/V) := by gcongr
      _ = _ := by field_simp
  have b3 : |fuv*bv| ≤ T*P2*X/V^2 := by
    rw [abs_mul]
    calc
      _ ≤ (T*R*X*G)*(P2*G/V) := by gcongr
      _ = (T*P2*X/V)*(R*G^2) := by ring
      _ ≤ (T*P2*X/V)*(1/V) := by gcongr
      _ = _ := by ring
  have b4 : |guv*fvv| ≤ CA*X/V^2 := by
    rw [abs_mul]
    calc
      _ ≤ (G/U)*(CA*R*X/V) := by gcongr
      _ = (CA*X/(U*V))*(R*G) := by ring
      _ ≤ (CA*X/(U*V))*(U/V) := by gcongr
      _ = _ := by field_simp
  have b5 : |fu*bvv| ≤ T*P3*X/V^2 := by
    rw [abs_mul]
    calc
      _ ≤ (T*R*X*G*V)*(P3*G/V^2) := by gcongr
      _ = (T*P3*X/V)*(R*G^2) := by field_simp
      _ ≤ (T*P3*X/V)*(1/V) := by gcongr
      _ = _ := by ring
  have b6 : |gu*fvvv| ≤ C3*X/V^2 := by
    rw [abs_mul]
    calc
      _ ≤ (1/U)*(C3*X*U/V^2) := by gcongr
      _ = _ := by field_simp
  have b7 : |(Λ/2)*Ωvv| ≤ (|Λ|/2)*CO*X/V^2 := by
    rw [abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have hh := mul_le_mul_of_nonneg_left hΩvv (show 0 ≤ |Λ|/2 by positivity)
    convert hh using 1; ring
  have hsum : |fuvv*b+guvv*fv+2*fuv*bv+2*guv*fvv+fu*bvv+gu*fvvv| ≤
      |fuvv*b|+|guvv*fv|+2*|fuv*bv|+2*|guv*fvv|+|fu*bvv|+|gu*fvvv| := by
    have h1 := abs_add_le (fuvv*b+guvv*fv+2*fuv*bv+2*guv*fvv+fu*bvv) (gu*fvvv)
    have h2 := abs_add_le (fuvv*b+guvv*fv+2*fuv*bv+2*guv*fvv) (fu*bvv)
    have h3 := abs_add_le (fuvv*b+guvv*fv+2*fuv*bv) (2*guv*fvv)
    have h4 := abs_add_le (fuvv*b+guvv*fv) (2*fuv*bv)
    have h5 := abs_add_le (fuvv*b) (guvv*fv)
    rw [show (2:ℝ)*guv*fvv = 2*(guv*fvv) by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at h3
    rw [show (2:ℝ)*fuv*bv = 2*(fuv*bv) by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at h4
    simp only [mul_assoc] at h1 h2 h3 h4 h5 ⊢
    linarith only [h1,h2,h3,h4,h5]
  rw [he]
  have ha := abs_add_le (-(fuvv*b+guvv*fv+2*fuv*bv+2*guv*fvv+fu*bvv+gu*fvvv)) ((Λ/2)*Ωvv)
  rw [abs_neg] at ha
  have hm := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add b1 b2)
    (mul_le_mul_of_nonneg_left b3 (by norm_num : (0:ℝ)≤2)))
    (mul_le_mul_of_nonneg_left b4 (by norm_num : (0:ℝ)≤2))) b5) b6
  have hall := add_le_add hm b7
  apply (ha.trans (add_le_add hsum le_rfl)).trans
  convert hall using 1; ring

/-- Graph node RIB-C3LAPSE, six exact product-difference terms
(RI-GAPS-B L330–333). -/
theorem ribC3lapse_product_algebra (a b av bv avv bvv ga gb gav gbv gavv gbvv : ℝ) :
    avv*b+2*av*bv+a*bvv-(gavv*gb+2*gav*gbv+ga*gbvv) =
      (avv-gavv)*b+gavv*(b-gb)+2*(av-gav)*bv+2*gav*(bv-gbv)+
        (a-ga)*bvv+ga*(bvv-gbvv) := by ring

end CriticalCollapse.Ria279
