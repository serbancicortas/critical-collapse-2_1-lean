module

public import CriticalCollapse.Proofs.Ria279.F2AlgebraFive
public import CriticalCollapse.Proofs.Ria279.F2CoefficientFive

@[expose] public section
namespace CriticalCollapse.Ria279

/-- Graph node RIB-F2, P-F2 (RI-GAPS-B L230–251): all six terms
are bounded from the listed pointwise radius, lapse and background
inputs. The non-improved P weight and cubic radius-error weight are
retained, and no improved lapse bound is an input. -/
theorem ribF2_pointwise_of_inputs5 {R RG U V X G C CR CO C3 Λ e p q Ω Ωv pv rvv rvvv
    P Q Pv Qv Pvv Qvv gu gv guv gvv guvv gvvv Fvv : ℝ}
    (hR : 0 < R) (hRG : 0 < RG) (hRGlo : 2*R/3 ≤ RG)
    (hU : 0 < U) (hV : 0 < V) (hVU : V ≤ U) (hRU : R ≤ U)
    (hX : 0 ≤ X) (hG : 0 ≤ G) (hC : 0 ≤ C)
    (hCR : 0 ≤ CR) (hCO : 0 ≤ CO) (hC3 : 0 ≤ C3)
    (hGV : G ≤ 1/V) (hUG : U*G ≤ X)
    (he : |e| ≤ C*min (R^3*X) (R^2*U))
    (hp : |p| ≤ C*R^2*X) (hq : |q| ≤ C*min (R^2*X) (R*U))
    (hΩ : |Ω| ≤ C*X) (hΩv : |Ωv| ≤ CO*X/V) (hpv : |pv| ≤ 3/4)
    (hrvv : |rvv| ≤ CR*R*X*U/V) (hrvvv : |rvvv| ≤ C3*X*(U/V)^2)
    (hP : P = e/(2*RG)+q) (hQ : Q = e/(2*RG)-p)
    (hPv : Pv = p/(2*RG)-e/(4*RG^2)+(Λ/2)*Ω*R)
    (hQv : Qv = p/(2*RG)-e/(4*RG^2)-rvv)
    (hPvv : Pvv = rvv/(2*RG)-p/(2*RG^2)+e/(4*RG^3)+(Λ/2)*(R*Ωv+Ω*pv))
    (hQvv : Qvv = rvv/(2*RG)-p/(2*RG^2)+e/(4*RG^3)-rvvv)
    (hgu : |gu| ≤ 1/U) (hgv : |gv| ≤ G)
    (hguv : |guv| ≤ G/U) (hgvv : |gvv| ≤ G/V)
    (hguvv : |guvv| ≤ G/(U*V)) (hgvvv : |gvvv| ≤ G/V^2)
    (hFvv : Fvv = -Pvv*gv-2*Pv*gvv-P*gvvv+Qvv*gu+2*Qv*guv+Q*guvv) :
    let CP := 2*C+(|Λ|/2)*C
    let CQ := 2*C+CR
    let CS := CR+2*C
    let CW := (|Λ|/2)*(CO+3*C/4)
    let CP2 := CS+CW
    let CQ2 := CS+C3
    |Fvv| ≤ (CP2+2*CP+4*C+CQ2+2*CQ)*X*U/V^2 := by
  intro CP CQ CS CW CP2 CQ2
  have hx : 1 ≤ U/V := (one_le_div hV).2 hVU
  have hCS : 0 ≤ CS := by dsimp only [CS]; positivity
  have hCW : 0 ≤ CW := by dsimp only [CW]; positivity
  have hCP : 0 ≤ CP := by dsimp only [CP]; positivity
  have hCQ : 0 ≤ CQ := by dsimp only [CQ]; positivity
  have hCP2 : 0 ≤ CP2 := add_nonneg hCS hCW
  have hCQ2 : 0 ≤ CQ2 := add_nonneg hCS hC3
  have hb := c2phiMain_coefficientBounds hR hRG hRGlo hU.le hX hC hp hq he
  have he' := he.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hC)
  have he'' : |e| ≤ C*R^3*X := by simpa only [mul_assoc] using he'
  have hs := ribF2_quotient_bound hR hRG hRGlo hV hVU hX hC hCR he'' hp hrvv
  have hw := ribF2_waveCoefficient_bound (Λ := Λ) hR.le hV hVU hRU hX hC hCO hΩ hΩv hpv
  have hrw : |(Λ/2)*Ω*R| ≤ (|Λ|/2)*C*R*X := by
    rw [abs_mul,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_nonneg hR.le]
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΩ (show 0 ≤ |Λ|/2 by positivity)) hR.le
    convert hm using 1; ring
  have hPv' : |Pv| ≤ CP*R*X := by
    rw [hPv]
    have hh := (abs_add_le (p/(2*RG)-e/(4*RG^2)) ((Λ/2)*Ω*R)).trans (add_le_add hb.2.2 hrw)
    dsimp only [CP]
    nlinarith only [hh]
  have hQv' : |Qv| ≤ CQ*R*X*U/V := by
    rw [hQv]
    have hh := (abs_sub (p/(2*RG)-e/(4*RG^2)) rvv).trans (add_le_add hb.2.2 hrvv)
    have hm := mul_le_mul_of_nonneg_left hx (show 0 ≤ 2*C*R*X by positivity)
    dsimp only [CQ]
    simp only [div_eq_mul_inv] at hh hm ⊢
    nlinarith only [hh,hm]
  have hPvv' : |Pvv| ≤ CP2*X*U/V := by
    rw [hPvv]
    have hh := (abs_add_le (rvv/(2*RG)-p/(2*RG^2)+e/(4*RG^3)) ((Λ/2)*(R*Ωv+Ω*pv))).trans (add_le_add hs hw)
    dsimp only [CP2,CS,CW]
    convert hh using 1; ring
  have hQvv' : |Qvv| ≤ CQ2*X*(U/V)^2 := by
    rw [hQvv]
    have hh := (abs_sub (rvv/(2*RG)-p/(2*RG^2)+e/(4*RG^3)) rvvv).trans (add_le_add hs hrvvv)
    have hx2 : U/V ≤ (U/V)^2 := by nlinarith only [hx,sq_nonneg (U/V-1)]
    have hm := mul_le_mul_of_nonneg_left hx2 (mul_nonneg hCS hX)
    dsimp only [CQ2]
    simp only [div_eq_mul_inv] at hh hm ⊢
    nlinarith only [hh,hm]
  exact ribF2_sixTerms hU hV hR.le hRU hX hG hC hCP hCQ hCP2 hCQ2 hGV hUG
    (by rw [hP]; exact hb.1) (by rw [hQ]; exact hb.2.1) hPv' hQv' hPvv' hQvv'
    hgu hgv hguv hgvv hguvv hgvvv hFvv

end CriticalCollapse.Ria279
