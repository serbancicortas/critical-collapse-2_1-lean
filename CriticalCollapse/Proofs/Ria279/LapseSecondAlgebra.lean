module

public import CriticalCollapse.Proofs.Ria279.C2ForcingAlgebra

@[expose] public section
namespace CriticalCollapse.Ria279

/-- Graph node RIB-LAPSE2, B19 (RI-GAPS-B L164–172): all five
commuted lapse terms have the T=X/V weight. G=(UV)^(-1/2),
Z=X*G, and the incoming E3b bound is used in the third product. -/
theorem ribLapse2_pointwise {R U V X G CE CV C2 CA CL Λ uvf pv guv a b pvv gu fvv Ωv Qv : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hR : 0 ≤ R) (hRU : R ≤ U)
    (hX : 0 ≤ X) (hG : 0 ≤ G) (hGsq : U*V*G^2 = 1)
    (hCE : 0 ≤ CE) (hCV : 0 ≤ CV) (hC2 : 0 ≤ C2) (hCA : 0 ≤ CA) (_hCL : 0 ≤ CL)
    (huvf : |uvf| ≤ CE*R*X*G) (hpv : |pv| ≤ CV*G)
    (hguv : |guv| ≤ G/U) (ha : |a| ≤ CE*R^2*X*G)
    (hb : |b| ≤ CE*R*X*G*V) (hpvv : |pvv| ≤ C2*G/V)
    (hgu : |gu| ≤ 1/U) (hfvv : |fvv| ≤ CA*R*X/V)
    (hΩv : |Ωv| ≤ CL*X/V)
    (he : Qv = -(uvf*pv+guv*a+b*pvv+gu*fvv)+(Λ/2)*Ωv) :
    |Qv| ≤ (CE*CV+CE+CE*C2+CA+(|Λ|/2)*CL)*X/V := by
  have hUG : U*G^2 = 1/V := by
    apply (eq_div_iff hV.ne').2
    nlinarith only [hGsq]
  have hRG : R*G^2 ≤ 1/V := (mul_le_mul_of_nonneg_right hRU (sq_nonneg G)).trans_eq hUG
  have hRU1 : R/U ≤ 1 := (div_le_one hU).2 hRU
  have hR2G : R^2*G^2/U ≤ 1/V := by
    calc
      _ = (R/U)*(R*G^2) := by ring
      _ ≤ 1*(1/V) := mul_le_mul hRU1 hRG (by positivity) (by norm_num : (0:ℝ) ≤ 1)
      _ = _ := one_mul _
  have h1 : |uvf*pv| ≤ CE*CV*X/V := by
    rw [abs_mul]
    calc
      _ ≤ (CE*R*X*G)*(CV*G) := mul_le_mul huvf hpv (abs_nonneg _) (by positivity)
      _ = (CE*CV*X)*(R*G^2) := by ring
      _ ≤ (CE*CV*X)*(1/V) := mul_le_mul_of_nonneg_left hRG (by positivity)
      _ = _ := by ring
  have h2 : |guv*a| ≤ CE*X/V := by
    rw [abs_mul]
    calc
      _ ≤ (G/U)*(CE*R^2*X*G) := mul_le_mul hguv ha (abs_nonneg _) (by positivity)
      _ = (CE*X)*(R^2*G^2/U) := by ring
      _ ≤ (CE*X)*(1/V) := mul_le_mul_of_nonneg_left hR2G (by positivity)
      _ = _ := by ring
  have h3 : |b*pvv| ≤ CE*C2*X/V := by
    rw [abs_mul]
    calc
      _ ≤ (CE*R*X*G*V)*(C2*G/V) := mul_le_mul hb hpvv (abs_nonneg _) (by positivity)
      _ = (CE*C2*X)*(R*G^2) := by field_simp
      _ ≤ (CE*C2*X)*(1/V) := mul_le_mul_of_nonneg_left hRG (by positivity)
      _ = _ := by ring
  have h4 : |gu*fvv| ≤ CA*X/V := by
    rw [abs_mul]
    calc
      _ ≤ (1/U)*(CA*R*X/V) := mul_le_mul hgu hfvv (abs_nonneg _) (by positivity)
      _ = (CA*X/V)*(R/U) := by ring
      _ ≤ (CA*X/V)*1 := mul_le_mul_of_nonneg_left hRU1 (by positivity)
      _ = _ := mul_one _
  have h5 : |(Λ/2)*Ωv| ≤ (|Λ|/2)*CL*X/V := by
    rw [abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    convert mul_le_mul_of_nonneg_left hΩv (show 0 ≤ |Λ|/2 by positivity) using 1; ring
  rw [he]
  have hh := abs_add_le (-(uvf*pv+guv*a+b*pvv+gu*fvv)) ((Λ/2)*Ωv)
  rw [abs_neg] at hh
  have hi := abs_add_le (uvf*pv+guv*a+b*pvv) (gu*fvv)
  have hj := abs_add_le (uvf*pv+guv*a) (b*pvv)
  have hk := abs_add_le (uvf*pv) (guv*a)
  calc
    _ ≤ |uvf*pv|+|guv*a|+|b*pvv|+|gu*fvv|+|(Λ/2)*Ωv| := by linarith only [hh,hi,hj,hk]
    _ ≤ CE*CV*X/V+CE*X/V+CE*C2*X/V+CA*X/V+(|Λ|/2)*CL*X/V :=
      add_le_add (add_le_add (add_le_add (add_le_add h1 h2) h3) h4) h5
    _ = _ := by ring

end CriticalCollapse.Ria279
