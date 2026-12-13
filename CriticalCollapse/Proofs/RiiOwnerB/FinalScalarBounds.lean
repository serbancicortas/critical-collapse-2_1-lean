module

public import CriticalCollapse.Proofs.RiiOwnerB.FinalScalarPowers
public import CriticalCollapse.Proofs.RiiOwnerB.SecondScalarMajorant

@[expose] public section

namespace CriticalCollapse.RiiOwnerB

/-- Graph node P:main-proposition-region-ii#dV2-phi (arXiv v1 L.1802):
the four radius/scalar product monomials obey the target weights,
with one explicit coefficient independent of the spacetime point. -/
theorem finalScalar_four_products {X Y m N q K L a : ℝ}
    (hX : 0 < X) (hY : 0 < Y) (hm : 0 < m) (hmX : m ≤ X) (hX1 : X ≤ 1)
    (hq : 0 ≤ q) (hK : 0 ≤ K) (hL : 0 ≤ L) (hYL : Y ≤ L)
    (hcurve : Y^N*m^(-1:ℝ) ≤ K) :
    Y^(N-1)*X^(q+1+a)+X^(2*q+5/2+a)+
      Y^(3*N-2)*X^(-1+a)+Y^(2*N-1)*X^(q+1/2+a) ≤
      (1+L+K^2+K*L)*(Y^(N-2)*X^a+X^(2*q+5/2+a)) := by
  have H := finalScalar_monomial_ratios hX hY hm hmX hX1 hq hK hL hYL hcurve
  have H1 := monomial_ratio_comparison (A := a) (B := N-2) (b := 1) hX hY (by simpa only [Real.rpow_one] using H.1)
  have H2 := monomial_ratio_comparison (A := a) (B := N-2) hX hY H.2.1
  have H3 := monomial_ratio_comparison (A := a) (B := N-2) hX hY H.2.2.1
  have e1 : N-2+1 = N-1 := by ring
  have e2 : N-2+2*N = 3*N-2 := by ring
  have e3 : N-2+(N+1) = 2*N-1 := by ring
  rw [e1] at H1
  rw [e2] at H2
  rw [e3] at H3
  have e4 : a+(q+1) = q+1+a := by ring
  have e5 : a+(-1) = -1+a := by ring
  have e6 : a+(q+1/2) = q+1/2+a := by ring
  rw [e4] at H1
  rw [e5] at H2
  rw [e6] at H3
  have Hsum := add_le_add (add_le_add H1 H2) H3
  have Hextra := mul_nonneg (show 0 ≤ L+K^2+K*L by positivity)
    (show 0 ≤ X^(2*q+5/2+a) by positivity)
  nlinarith only [Hsum,Hextra,show 0 ≤ Y^(N-2)*X^a by positivity]

/-- Graph node P:main-proposition-region-ii#dV2-phi (arXiv v1 L.1802):
the differentiated square-root factor has the precise two-term bound. -/
theorem finalScalar_weight_correction {X Y m N q K L r rv pv C B : ℝ}
    (hX : 0 < X) (hY : 0 < Y) (hm : 0 < m) (hmX : m ≤ X) (hX1 : X ≤ 1)
    (hq : 0 ≤ q) (hK : 0 ≤ K) (hL : 0 ≤ L) (hYL : Y ≤ L)
    (hcurve : Y^N*m^(-1:ℝ) ≤ K) (hr : X/4 ≤ r) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hrv : |rv| ≤ C*(X^(q+2)+Y^(2*N-1)))
    (hpv : |pv| ≤ B*(Y^(N-1)*X^(-(1/2):ℝ)+X^(q+1))) :
    |rv/(2*Real.sqrt r)*pv| ≤ C*B*(1+L+K^2+K*L)*(Y^(N-2)+X^(2*q+5/2)) := by
  have hrp : 0 < r := (by positivity : 0 < X/4).trans_le hr
  have H := mul_le_mul (mul_le_mul hrv hpv (abs_nonneg _) (by positivity))
    (inverse_sqrt_radius_le hX hr) (by positivity) (by positivity)
  have Hexp : |rv/(2*Real.sqrt r)*pv| ≤ C*B*
      (Y^(N-1)*X^(q+1)+X^(2*q+5/2)+Y^(3*N-2)*X^(-1:ℝ)+Y^(2*N-1)*X^(q+1/2)) := by
    calc
      _ = (|rv| *|pv|)*(1/(2*Real.sqrt r)) := by
        rw [abs_mul,abs_div,abs_of_pos (by positivity : 0 < 2*Real.sqrt r)]; ring
      _ ≤ _ := H
      _ = _ := by
        calc
          _ = C*B*(Y^(N-1)*(X^(q+2)*X^(-(1/2):ℝ)*X^(-(1/2):ℝ))+
            X^(q+2)*X^(q+1)*X^(-(1/2):ℝ)+
            (Y^(2*N-1)*Y^(N-1))*(X^(-(1/2):ℝ)*X^(-(1/2):ℝ))+
            Y^(2*N-1)*(X^(q+1)*X^(-(1/2):ℝ))) := by ring
          _ = _ := by simp only [← Real.rpow_add hX,← Real.rpow_add hY]; ring_nf
  have Hfour := finalScalar_four_products (a := 0) hX hY hm hmX hX1 hq hK hL hYL hcurve
  simp only [add_zero,Real.rpow_zero,mul_one] at Hfour
  exact Hexp.trans (by convert mul_le_mul_of_nonneg_left Hfour (mul_nonneg hC hB) using 1; ring)

/-- Graph node P:main-proposition-region-ii#dV2-phi (arXiv v1 L.1802):
the source differentiated wave products have the mixed third-derivative
weight; this is the product containing the corrected coefficient three. -/
theorem finalScalar_radius_mixed_product {X Y m N q K L rv pv C B : ℝ}
    (hX : 0 < X) (hY : 0 < Y) (hm : 0 < m) (hmX : m ≤ X) (hX1 : X ≤ 1)
    (hq : 0 ≤ q) (hK : 0 ≤ K) (hL : 0 ≤ L) (hYL : Y ≤ L)
    (hcurve : Y^N*m^(-1:ℝ) ≤ K) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hrv : |rv| ≤ C*(X^(q+2)+Y^(2*N-1)))
    (hpv : |pv| ≤ B*(Y^(N-1)*X^(-(3/2):ℝ)+X^q)) :
    |rv*pv| *X^(-1:ℝ) ≤ C*B*(1+L+K^2+K*L)*(Y^(N-2)*X^(-(3/2):ℝ)+X^(2*q+1)) := by
  have H := mul_le_mul_of_nonneg_right
    (mul_le_mul hrv hpv (abs_nonneg _) (by positivity)) (show 0 ≤ X^(-1:ℝ) by positivity)
  rw [← abs_mul] at H
  have Hexp : |rv*pv| *X^(-1:ℝ) ≤ C*B*
      (Y^(N-1)*X^(q-1/2)+X^(2*q+1)+Y^(3*N-2)*X^(-(5/2):ℝ)+Y^(2*N-1)*X^(q-1)) := by
    apply H.trans_eq
    calc
      _ = C*B*(Y^(N-1)*(X^(q+2)*X^(-(3/2):ℝ)*X^(-1:ℝ))+
        X^(q+2)*X^q*X^(-1:ℝ)+
        (Y^(2*N-1)*Y^(N-1))*(X^(-(3/2):ℝ)*X^(-1:ℝ))+
        Y^(2*N-1)*(X^q*X^(-1:ℝ))) := by ring
      _ = _ := by simp only [← Real.rpow_add hX,← Real.rpow_add hY]; ring_nf
  have Hfour := finalScalar_four_products (a := -(3/2)) hX hY hm hmX hX1 hq hK hL hYL hcurve
  ring_nf at Hfour ⊢
  exact Hexp.trans (by convert mul_le_mul_of_nonneg_left Hfour (mul_nonneg hC hB) using 1 <;> ring_nf)

/-- Graph node P:main-proposition-region-ii#dV2-phi (arXiv v1 L.1802):
the actual transport, boundary order and I2 bound give the weighted second
scalar estimate, including the differentiated square-root correction. -/
theorem finalScalar_second_bound {X Y m N q K L r rv pv pvv W tr I C B T D : ℝ}
    (hX : 0 < X) (hY : 0 < Y) (hm : 0 < m) (hmX : m ≤ X) (hX1 : X ≤ 1)
    (hq : 0 ≤ q) (hK : 0 ≤ K) (hL : 0 ≤ L) (hYL : Y ≤ L)
    (hcurve : Y^N*m^(-1:ℝ) ≤ K) (hr : X/4 ≤ r) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hrv : |rv| ≤ C*(X^(q+2)+Y^(2*N-1)))
    (hpv : |pv| ≤ B*(Y^(N-1)*X^(-(1/2):ℝ)+X^(q+1)))
    (htr : |tr| ≤ T*Y^(N-2))
    (hI : |I| ≤ D*(X^(2*q+5/2)+Y^(2*N-2)*m^(-1:ℝ)))
    (hD : 0 ≤ D) (htransport : W = tr-I)
    (hweight : W = rv/(2*Real.sqrt r)*pv+Real.sqrt r*pvv) :
    |Real.sqrt r*pvv| ≤ (T+D*(1+K)+C*B*(1+L+K^2+K*L))*(Y^(N-2)+X^(2*q+5/2)) := by
  have Hcorr := finalScalar_weight_correction hX hY hm hmX hX1 hq hK hL hYL hcurve hr hC hB hrv hpv
  have Hcurve' : Y^(2*N-2)*m^(-1:ℝ) ≤ K*Y^(N-2) := by
    have H := mul_le_mul_of_nonneg_right hcurve (show 0 ≤ Y^(N-2) by positivity)
    apply le_trans _ H
    apply le_of_eq
    calc
      _ = (Y^N*Y^(N-2))*m^(-1:ℝ) := by rw [← Real.rpow_add hY]; congr 2; ring
      _ = _ := by ring
  have HIt := hI.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl Hcurve') hD)
  have he : Real.sqrt r*pvv = tr-I-rv/(2*Real.sqrt r)*pv := by linarith only [htransport,hweight]
  rw [he]
  have H := (abs_sub (tr-I) (rv/(2*Real.sqrt r)*pv)).trans (add_le_add (abs_sub tr I) le_rfl)
  have H' := H.trans (add_le_add (add_le_add htr HIt) Hcorr)
  have HT : 0 ≤ T := by
    have HY := Real.rpow_pos_of_pos hY (N-2)
    nlinarith [abs_nonneg tr]
  have Hextra := mul_nonneg HT (show 0 ≤ X^(2*q+5/2) by positivity)
  have Hextra2 := mul_nonneg (mul_nonneg hD hK) (show 0 ≤ X^(2*q+5/2) by positivity)
  nlinarith only [H',Hextra,Hextra2,show 0 ≤ D*Y^(N-2) by positivity]

/-- Graph node P:main-proposition-region-ii#dV2-phi (arXiv v1 L.1802):
the weighted second estimate divided by the source radius has the mixed
third-derivative weight. -/
theorem finalScalar_second_div_radius {X Y N q r s S : ℝ}
    (hX : 0 < X) (hY : 0 < Y) (hr : X/4 ≤ r) (hS : 0 ≤ S)
    (hs : |Real.sqrt r*s| ≤ S*(Y^(N-2)+X^(2*q+5/2))) :
    |s| *X^(-1:ℝ) ≤ 2*S*(Y^(N-2)*X^(-(3/2):ℝ)+X^(2*q+1)) := by
  have hrp : 0 < r := (by positivity : 0 < X/4).trans_le hr
  have hrroot := Real.sqrt_pos.mpr hrp
  have Hroot : (Real.sqrt r)⁻¹ ≤ 2*X^(-(1/2):ℝ) := by
    have H := inverse_sqrt_radius_le hX hr
    have he : (Real.sqrt r)⁻¹ = 2*(1/(2*Real.sqrt r)) := by field_simp
    rw [he]; linarith only [H]
  have H := mul_le_mul hs Hroot (by positivity) (by positivity)
  rw [abs_mul,abs_of_pos hrroot] at H
  have he : (Real.sqrt r*|s|)*(Real.sqrt r)⁻¹ = |s| := by field_simp
  rw [he] at H
  apply (mul_le_mul_of_nonneg_right H (show 0 ≤ X^(-1:ℝ) by positivity)).trans_eq
  calc
    _ = 2*S*(Y^(N-2)*(X^(-(1/2):ℝ)*X^(-1:ℝ))+
      X^(2*q+5/2)*X^(-(1/2):ℝ)*X^(-1:ℝ)) := by ring
    _ = _ := by simp only [← Real.rpow_add hX]; ring_nf

end CriticalCollapse.RiiOwnerB
