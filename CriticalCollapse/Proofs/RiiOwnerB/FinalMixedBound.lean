module

public import CriticalCollapse.Proofs.RiiOwnerB.FinalScalarBounds

@[expose] public section

namespace CriticalCollapse.RiiOwnerB

/-- Graph node P:main-proposition-region-ii#dV2-phi (arXiv v1 L.1802–1804):
the differentiated source equation gives the exact mixed third-scalar
bound from the actual coefficient estimates and B8 interpolation. -/
theorem finalScalar_mixed_bound {X Y m N q K L r ru rv ruv rvv pu pv puv pvv puvv C B A E S J : ℝ}
    (hX : 0 < X) (hY : 0 < Y) (hm : 0 < m) (hmX : m ≤ X) (hX1 : X ≤ 1)
    (hq : 0 ≤ q) (hK : 0 ≤ K) (hL : 0 ≤ L) (hYL : Y ≤ L)
    (hcurve : Y^N*m^(-1:ℝ) ≤ K) (hr : X/4 ≤ r)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hA : 0 ≤ A) (hE : 0 ≤ E) (hS : 0 ≤ S)
    (hru : |ru| ≤ C+1)
    (hrv : |rv| ≤ C*(X^(q+2)+Y^(2*N-1)))
    (hruv : |ruv| ≤ C*X^(q+1))
    (hrvv : |rvv| ≤ E*(X^(2*q+3)+X^(q+2)*(Y^(N-1)*m^(-(1/2):ℝ))+Y^(2*N-2)))
    (hpu : |pu| ≤ A*X^(-1:ℝ))
    (hpv : |pv| ≤ B*(Y^(N-1)*X^(-(1/2):ℝ)+X^(q+1)))
    (hpuv : |puv| ≤ B*(Y^(N-1)*X^(-(3/2):ℝ)+X^q))
    (hpvv : |Real.sqrt r*pvv| ≤ S*(Y^(N-2)+X^(2*q+5/2)))
    (hinterp : X^q*(Y^(N-1)*m^(-(1/2):ℝ)) ≤ J*(X^(-(3/2):ℝ)*Y^(N-2)+X^(2*q+1)))
    (heq : 2*r*puvv = -3*rv*puv-ruv*pv-ru*pvv-rvv*pu) :
    |puvv| ≤ 2*(3*C*B*(1+L+K^2+K*L)+C*B*(1+L)+
        (C+1)*(2*S)+E*A*(1+J+K))*(Y^(N-2)*X^(-(3/2):ℝ)+X^(2*q+1)) := by
  let Z := Y^(N-2)*X^(-(3/2):ℝ)+X^(2*q+1)
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have H1 := finalScalar_radius_mixed_product hX hY hm hmX hX1 hq hK hL hYL hcurve hC hB hrv hpuv
  have H2 : |ruv*pv| *X^(-1:ℝ) ≤ C*B*(1+L)*Z := by
    have H := mul_le_mul_of_nonneg_right
      (mul_le_mul hruv hpv (abs_nonneg _) (by positivity)) (show 0 ≤ X^(-1:ℝ) by positivity)
    rw [← abs_mul] at H
    have Hexp : |ruv*pv| *X^(-1:ℝ) ≤ C*B*(Y^(N-1)*X^(q-1/2)+X^(2*q+1)) := by
      apply H.trans_eq
      calc
        _ = C*B*(Y^(N-1)*(X^(q+1)*X^(-(1/2):ℝ)*X^(-1:ℝ))+X^(q+1)*X^(q+1)*X^(-1:ℝ)) := by ring
        _ = _ := by simp only [← Real.rpow_add hX]; ring_nf
    have Hratio := (finalScalar_monomial_ratios hX hY hm hmX hX1 hq hK hL hYL hcurve).1
    have Htarget := monomial_ratio_comparison (A := -(3/2)) (B := N-2) (b := 1) hX hY (by simpa only [Real.rpow_one] using Hratio)
    have Htarget' : Y^(N-1)*X^(q-1/2) ≤ L*(Y^(N-2)*X^(-(3/2):ℝ)) := by
      convert Htarget using 1; congr 2 <;> ring
    have Hsum := add_le_add_right Htarget' (X^(2*q+1))
    have H' := mul_le_mul_of_nonneg_left Hsum (mul_nonneg hC hB)
    dsimp only [Z]
    have Hextra := mul_nonneg (show 0 ≤ C*B*L by positivity) (show 0 ≤ X^(2*q+1) by positivity)
    nlinarith only [Hexp,H',Hextra,show 0 ≤ C*B*(Y^(N-2)*X^(-(3/2):ℝ)) by positivity]
  have H3 : |ru*pvv| *X^(-1:ℝ) ≤ (C+1)*(2*S)*Z := by
    rw [abs_mul,mul_assoc]
    convert mul_le_mul hru (finalScalar_second_div_radius hX hY hr hS hpvv) (by positivity) (by positivity) using 1; ring
  have H4 : |rvv*pu| *X^(-1:ℝ) ≤ E*A*(1+J+K)*Z := by
    have H := mul_le_mul_of_nonneg_right
      (mul_le_mul hrvv hpu (abs_nonneg _) (by positivity)) (show 0 ≤ X^(-1:ℝ) by positivity)
    rw [← abs_mul] at H
    have Hexp : |rvv*pu| *X^(-1:ℝ) ≤ E*A*(X^(2*q+1)+
        X^q*(Y^(N-1)*m^(-(1/2):ℝ))+Y^(2*N-2)*X^(-2:ℝ)) := by
      apply H.trans_eq
      calc
        _ = E*A*(X^(2*q+3)*X^(-1:ℝ)*X^(-1:ℝ)+
          (X^(q+2)*X^(-1:ℝ)*X^(-1:ℝ))*(Y^(N-1)*m^(-(1/2):ℝ))+
          Y^(2*N-2)*(X^(-1:ℝ)*X^(-1:ℝ))) := by ring
        _ = _ := by simp only [← Real.rpow_add hX]; ring_nf
    have Hratio := (finalScalar_monomial_ratios hX hY hm hmX hX1 hq hK hL hYL hcurve).2.2.2
    have Htarget := monomial_ratio_comparison (A := -(3/2)) (B := N-2) hX hY Hratio
    have Htarget' : Y^(2*N-2)*X^(-2:ℝ) ≤ K*(Y^(N-2)*X^(-(3/2):ℝ)) := by
      convert Htarget using 1; congr 2 <;> ring
    have Hsum := add_le_add (add_le_add (le_refl (X^(2*q+1))) hinterp) Htarget'
    have H' := mul_le_mul_of_nonneg_left Hsum (mul_nonneg hE hA)
    have Hextra := mul_nonneg (show 0 ≤ E*A*K by positivity) (show 0 ≤ X^(2*q+1) by positivity)
    dsimp only [Z] at *
    nlinarith only [Hexp,H',Hextra,show 0 ≤ E*A*(Y^(N-2)*X^(-(3/2):ℝ)) by positivity]
  have hrp : 0 < r := (by positivity : 0 < X/4).trans_le hr
  have Hinv : 1/(2*r) ≤ 2*X^(-1:ℝ) := by
    rw [Real.rpow_neg_one]
    apply (div_le_iff₀ (by positivity : 0 < 2*r)).2
    have H : X ≤ 4*r := by linarith
    field_simp
    nlinarith only [H]
  have Habs : |puvv| ≤ (3*|rv*puv|+|ruv*pv|+|ru*pvv|+|rvv*pu|)/(2*r) := by
    have H : |-3*rv*puv-ruv*pv-ru*pvv-rvv*pu| ≤
        |-3*rv*puv|+|ruv*pv|+|ru*pvv|+|rvv*pu| := by
      calc
        _ ≤ |-3*rv*puv-ruv*pv-ru*pvv|+|rvv*pu| := abs_sub _ _
        _ ≤ (|-3*rv*puv-ruv*pv|+|ru*pvv|)+|rvv*pu| := add_le_add (abs_sub _ _) le_rfl
        _ ≤ _ := add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl
    have h3 : |-3*rv*puv| = 3*|rv*puv| := by rw [show -3*rv*puv = -3*(rv*puv) by ring,abs_mul]; norm_num
    rw [← heq,abs_mul,abs_mul,abs_of_pos hrp] at H
    norm_num only [show |(2:ℝ)| = 2 by norm_num] at H
    rw [h3] at H
    exact (le_div_iff₀ (by positivity : 0 < 2*r)).2 (by nlinarith only [H])
  apply Habs.trans
  have Hmul := mul_le_mul_of_nonneg_left Hinv
    (show 0 ≤ 3*|rv*puv|+|ruv*pv|+|ru*pvv|+|rvv*pu| by positivity)
  rw [← div_eq_mul_one_div] at Hmul
  apply Hmul.trans
  have Hsum := add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left H1 (by norm_num : (0:ℝ) ≤ 3)) H2) H3) H4
  change _ ≤ 2*(3*C*B*(1+L+K^2+K*L)+C*B*(1+L)+(C+1)*(2*S)+E*A*(1+J+K))*Z
  nlinarith only [Hsum]

end CriticalCollapse.RiiOwnerB
