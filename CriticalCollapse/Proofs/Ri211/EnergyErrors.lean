module

public import CriticalCollapse.Proofs.Ri211.EnergyFinite
public import CriticalCollapse.Proofs.GarfR.EnergyAlgebra

@[expose] public section
namespace CriticalCollapse.Ri211
open Set MeasureTheory DoubleNull CentreExt GarfExact LocRi191

/-- Graph node RIA-ES: the cubic error is bounded by
its quadratic scalar density with coefficient 2C*r*X, slightly sharper than
the displayed 3C coefficient. This uses only the H-r derivative weights. -/
theorem riaEs_errorI_pointwise {r a b q p C X : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    (hX : 0 ≤ X) (hp : |p| ≤ C*r^2*X) (hq : |q| ≤ C*r^2*X) :
    |GarfR.energyErrorI r a b q p| ≤ 2*C*r*X*(a^2+b^2) := by
  have he : |GarfR.energyErrorI r a b q p| = |a-b| *|q*b+p*a|/r := by
    simp only [GarfR.energyErrorI,abs_div,abs_mul,abs_neg,abs_of_pos hr]
  have hs : |a-b| ≤ |a|+|b| := abs_sub _ _
  have hm : |q*b+p*a| ≤ C*r^2*X*(|a|+|b|) := by
    have hh := abs_add_le (q*b) (p*a)
    rw [abs_mul,abs_mul] at hh
    nlinarith only [hh,mul_le_mul_of_nonneg_right hp (abs_nonneg a),
      mul_le_mul_of_nonneg_right hq (abs_nonneg b)]
  have hprod := mul_le_mul hs hm (abs_nonneg (q*b+p*a)) (by positivity : 0 ≤ |a|+|b|)
  have hquad : (|a|+|b|)^2 ≤ 2*(a^2+b^2) := by
    nlinarith only [sq_nonneg (|a|-|b|),sq_abs a,sq_abs b]
  have hquad' := mul_le_mul_of_nonneg_left hquad (show 0 ≤ C*r^2*X by positivity)
  rw [he]
  apply (div_le_iff₀ hr).2
  nlinarith only [hprod,hquad']

/-- Graph node RIA-ES: the two logarithmic radius
differences have exactly the H-r first/min weights. The hypothesis r<=2R is
the conclusion of riaEs_radius_upper in geometric notation. -/
theorem riaEs_logRadius_scalar {r R p q C X U : ℝ}
    (hr : 0 < r) (hR : 0 < R) (hrR : r ≤ 2*R) (hC : 0 ≤ C)
    (hX : 0 ≤ X) (hU : 0 ≤ U)
    (hp : |p-1/2| ≤ C*r^2*X)
    (hq : |q+1/2| ≤ C*min (r^2*X) (r*U))
    (hrr : |r-R| ≤ C*min (r^3*X) (r^2*U)) :
    |q/r+(1/2)/R| ≤ 2*C*min (r*X) U ∧
      |p/r-(1/2)/R| ≤ 2*C*r*X := by
  have hden : 0 < 2*r*R := by positivity
  have hrad : |r-R|/(2*r*R) ≤ C*min (r*X) U := by
    have hscale : |r-R| ≤ C*r^2*min (r*X) U := by
      convert hrr using 1
      calc
        C*r^2*min (r*X) U = C*(r^2*min (r*X) U) := by ring
        _ = C*min (r^3*X) (r^2*U) := by
          rw [mul_min_of_nonneg _ _ (sq_nonneg r)]
          congr 1; ring
    apply (div_le_iff₀ hden).2
    have hge := mul_le_mul_of_nonneg_left hrR
      (show 0 ≤ C*r*min (r*X) U by positivity)
    nlinarith only [hscale,hge]
  have hq' : |q+1/2|/r ≤ C*min (r*X) U := by
    apply (div_le_iff₀ hr).2
    convert hq using 1
    calc
      C*min (r*X) U*r = C*(r*min (r*X) U) := by ring
      _ = C*min (r^2*X) (r*U) := by
        rw [mul_min_of_nonneg _ _ hr.le]
        congr 1; ring
  have hp' : |p-1/2|/r ≤ C*r*X := by
    apply (div_le_iff₀ hr).2
    nlinarith only [hp]
  have hu : q/r+(1/2)/R = (q+1/2)/r+(r-R)/(2*r*R) := by field_simp; ring
  have hv : p/r-(1/2)/R = (p-1/2)/r-(r-R)/(2*r*R) := by field_simp; ring
  constructor
  · rw [hu]
    have hh := abs_add_le ((q+1/2)/r) ((r-R)/(2*r*R))
    rw [abs_div,abs_div,abs_of_pos hr,abs_of_pos hden] at hh
    linarith only [hh,hq',hrad]
  · rw [hv]
    have hh := abs_sub ((p-1/2)/r) ((r-R)/(2*r*R))
    rw [abs_div,abs_div,abs_of_pos hr,abs_of_pos hden] at hh
    have hm := mul_le_mul_of_nonneg_left (min_le_left (r*X) U) (show 0 ≤ C by exact hC)
    nlinarith only [hh,hp',hrad,hm]

/-- Graph node RIA-ES: separate the source error II
into the incoming Schwarz kernel w and the two outgoing kernels w1,w2.
The bounds on lU and lV are the preceding logarithmic-radius conclusion. -/
theorem riaEs_errorII_pointwise {a b lU lV gU gV r C X U H : ℝ}
    (hr : 0 ≤ r) (hC : 0 ≤ C) (hX : 0 ≤ X) (hU : 0 < U) (hH : 0 ≤ H)
    (hUH : U⁻¹ ≤ H) (hgU : |gU| ≤ U⁻¹) (hgV : |gV| ≤ H)
    (hlU : |lU| ≤ 2*C*min (r*X) U) (hlV : |lV| ≤ 2*C*r*X) :
    |GarfR.energyErrorII a b lU lV gU gV| ≤
      4*C*(r*X*H)*|a|+2*C*(r*X/U+U*H)*|b| := by
  have hI := GarfR.riaEi_errorII_bound a b lU lV gU gV
  simp only [abs_mul] at hI
  have hLUx : |lU| ≤ 2*C*r*X := hlU.trans (by
    nlinarith only [mul_le_mul_of_nonneg_left (min_le_left (r*X) U) (show 0 ≤ 2*C by positivity)])
  have hLUu : |lU| ≤ 2*C*U := hlU.trans
    (mul_le_mul_of_nonneg_left (min_le_right (r*X) U) (by positivity))
  have hGU : |gU| ≤ H := hgU.trans hUH
  have ha1 := mul_le_mul (mul_le_mul hGU hlV (abs_nonneg lV) hH) le_rfl
    (abs_nonneg a) (show 0 ≤ H*(2*C*r*X) by positivity)
  have ha2 := mul_le_mul (mul_le_mul hgV hLUx (abs_nonneg lU) hH) le_rfl
    (abs_nonneg a) (show 0 ≤ H*(2*C*r*X) by positivity)
  have hb1 := mul_le_mul (mul_le_mul hgU hlV (abs_nonneg lV) (inv_nonneg.mpr hU.le)) le_rfl
    (abs_nonneg b) (show 0 ≤ U⁻¹*(2*C*r*X) by positivity)
  have hb2 := mul_le_mul (mul_le_mul hgV hLUu (abs_nonneg lU) hH) le_rfl
    (abs_nonneg b) (show 0 ≤ H*(2*C*U) by positivity)
  rw [div_eq_mul_inv]
  nlinarith only [hI,ha1,ha2,hb1,hb2]

end CriticalCollapse.Ri211
