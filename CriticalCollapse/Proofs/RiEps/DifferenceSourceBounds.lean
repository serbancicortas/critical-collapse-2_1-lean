module

public import CriticalCollapse.Proofs.RiEps.DifferenceForcing

@[expose] public section
namespace CriticalCollapse.RiEps

/-- Graph node RIE-DU (RIEOPEN-CLOSE §4.2, TD): all eight source
products have the D-uu weight. E denotes epsilon/theta, W=X^(1/2),
T=X^theta and A=X^(c²). The background third scalar jet is used only
with its radius gain, so no division by r or positive radius is needed. -/
theorem scalarDifference_secondU_source_algebra
    {B U W T A r eps E dr dru drv druu druv q ruu ruv
      pu pv puv puu puuv du dv duv : ℝ}
    (hB : 0 ≤ B) (hU : 0 < U) (hU1 : U ≤ 1)
    (hW : 1 ≤ W) (hT : 1 ≤ T) (hA : 0 ≤ A)
    (heps : 0 ≤ eps) (heE : eps ≤ E)
    (hr : 0 ≤ r) (hrU : r ≤ U) (hscale : r*U*A ≤ B)
    (hdr : |dr| ≤ B*eps*r^2*U) (hdru : |dru| ≤ B*eps*r*U)
    (hdrv : |drv| ≤ B*eps*r^2*A*T)
    (hdruu : |druu| ≤ B*E*U) (hdruv : |druv| ≤ B*E*r*A*T)
    (hq : |q| ≤ B) (hruu : |ruu| ≤ B*U) (hruv : |ruv| ≤ B*r*A)
    (hpu : |pu| ≤ B/U) (hpv : |pv| ≤ B/U*W)
    (hpuv : |puv| ≤ B/U^2*W) (hpuu : |puu| ≤ B/U^2*W)
    (hpuuv : r*|puuv| ≤ B/U^2*W)
    (hdu : |du| ≤ B*eps) (hdv : |dv| ≤ B*E*r^2/U*A*W*T)
    (hduv : |duv| ≤ B*E*r/U*A*W*T) :
    |-(3*dru*puv+2*dr*puuv+druu*pv+druv*pu+drv*puu)-
      3*q*duv-ruu*dv-ruv*du| ≤ (6*B^2+7*B^3)*E/U^2*W*T := by
  have hE : 0 ≤ E := heps.trans heE
  have hW0 : 0 ≤ W := le_trans (by norm_num) hW
  have hT0 : 0 ≤ T := le_trans (by norm_num) hT
  have hU2 : U^2 ≤ 1 := by nlinarith only [sq_nonneg U,mul_nonneg (sub_nonneg.mpr hU1) (by positivity : 0 ≤ 1+U)]
  have hU2U : U^2 ≤ U := by nlinarith only [mul_nonneg hU.le (sub_nonneg.mpr hU1)]
  have hE1 : E ≤ E/U^2 := (le_div_iff₀ (sq_pos_of_pos hU)).2
    (by nlinarith only [mul_nonneg hE (sub_nonneg.mpr hU2)])
  have hE2 : E/U ≤ E/U^2 := div_le_div_of_nonneg_left hE (sq_pos_of_pos hU) hU2U
  have hBase : E*W ≤ E/U^2*W*T := by
    calc
      _ ≤ E/U^2*W := by gcongr
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hT
  have hBaseT : E/U^2*T ≤ E/U^2*W*T :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hW) hT0
  have hBaseU : E/U ≤ E/U^2*W*T := by
    calc
      _ ≤ E/U^2 := hE2
      _ ≤ E/U^2*W := le_mul_of_one_le_right (by positivity) hW
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hT
  have hr2 : r^2*A ≤ B := by
    calc
      _ = r*r*A := by ring
      _ ≤ r*U*A := by gcongr
      _ ≤ B := hscale
  have hdru2 : |dru| ≤ B*eps*U*U := hdru.trans (by gcongr)
  have h1 : |3*dru*puv| ≤ 3*B^2*(E/U^2*W*T) := by
    simp only [abs_mul,show |(3:ℝ)| = 3 by norm_num]
    calc
      _ ≤ 3*(B*eps*U*U)*(B/U^2*W) := by gcongr
      _ = 3*B^2*(eps*W) := by field_simp
      _ ≤ 3*B^2*(E*W) := by gcongr
      _ ≤ _ := by gcongr
  have h2 : |2*dr*puuv| ≤ 2*B^2*(E/U^2*W*T) := by
    simp only [abs_mul,show |(2:ℝ)| = 2 by norm_num]
    calc
      _ ≤ 2*(B*eps*r^2*U)*|puuv| := by gcongr
      _ = 2*B*eps*U*r*(r*|puuv|) := by ring
      _ ≤ 2*B*eps*U*U*(B/U^2*W) := by gcongr
      _ = 2*B^2*(eps*W) := by field_simp
      _ ≤ 2*B^2*(E*W) := by gcongr
      _ ≤ _ := by gcongr
  have h3 : |druu*pv| ≤ B^2*(E/U^2*W*T) := by
    rw [abs_mul]
    calc
      _ ≤ (B*E*U)*(B/U*W) := by gcongr
      _ = B^2*(E*W) := by field_simp
      _ ≤ _ := by gcongr
  have h4 : |druv*pu| ≤ B^3*(E/U^2*W*T) := by
    rw [abs_mul]
    calc
      _ ≤ (B*E*r*A*T)*(B/U) := by gcongr
      _ = B^2*(r*U*A)*(E/U^2*T) := by field_simp
      _ ≤ B^2*B*(E/U^2*W*T) := by gcongr
      _ = _ := by ring
  have h5 : |drv*puu| ≤ B^3*(E/U^2*W*T) := by
    rw [abs_mul]
    calc
      _ ≤ (B*eps*r^2*A*T)*(B/U^2*W) := by gcongr
      _ = B^2*(r^2*A)*(eps/U^2*W*T) := by ring
      _ ≤ B^2*B*(E/U^2*W*T) := by gcongr
      _ = _ := by ring
  have h6 : |3*q*duv| ≤ 3*B^3*(E/U^2*W*T) := by
    simp only [abs_mul,show |(3:ℝ)| = 3 by norm_num]
    calc
      _ ≤ 3*B*(B*E*r/U*A*W*T) := by gcongr
      _ = 3*B^2*(r*U*A)*(E/U^2*W*T) := by field_simp
      _ ≤ 3*B^2*B*(E/U^2*W*T) := by gcongr
      _ = _ := by ring
  have h7 : |ruu*dv| ≤ B^3*(E/U^2*W*T) := by
    rw [abs_mul]
    calc
      _ ≤ (B*U)*(B*E*r^2/U*A*W*T) := by gcongr
      _ = B^2*(r^2*A)*(E*W*T) := by field_simp
      _ ≤ B^2*B*(E/U^2*W*T) := by gcongr
      _ = _ := by ring
  have h8 : |ruv*du| ≤ B^3*(E/U^2*W*T) := by
    rw [abs_mul]
    calc
      _ ≤ (B*r*A)*(B*eps) := by gcongr
      _ = B^2*(r*U*A)*(eps/U) := by field_simp
      _ ≤ B^2*B*(E/U) := by gcongr
      _ ≤ B^2*B*(E/U^2*W*T) := by gcongr
      _ = _ := by ring
  have hsum : |-(3*dru*puv+2*dr*puuv+druu*pv+druv*pu+drv*puu)-3*q*duv-ruu*dv-ruv*du| ≤
      |3*dru*puv|+|2*dr*puuv|+|druu*pv|+|druv*pu|+|drv*puu|+
      |3*q*duv|+|ruu*dv|+|ruv*du| := by
    have h1 := abs_add_le (3*dru*puv) (2*dr*puuv)
    have h2 := abs_add_le (3*dru*puv+2*dr*puuv) (druu*pv)
    have h3 := abs_add_le (3*dru*puv+2*dr*puuv+druu*pv) (druv*pu)
    have h4 := abs_add_le (3*dru*puv+2*dr*puuv+druu*pv+druv*pu) (drv*puu)
    have h5 := abs_sub (-(3*dru*puv+2*dr*puuv+druu*pv+druv*pu+drv*puu)) (3*q*duv)
    have h6 := abs_sub (-(3*dru*puv+2*dr*puuv+druu*pv+druv*pu+drv*puu)-3*q*duv) (ruu*dv)
    have h7 := abs_sub (-(3*dru*puv+2*dr*puuv+druu*pv+druv*pu+drv*puu)-3*q*duv-ruu*dv) (ruv*du)
    rw [abs_neg] at h5
    linarith only [h1,h2,h3,h4,h5,h6,h7]
  calc
    _ ≤ _ := hsum
    _ ≤ 3*B^2*(E/U^2*W*T)+2*B^2*(E/U^2*W*T)+B^2*(E/U^2*W*T)+
      B^3*(E/U^2*W*T)+B^3*(E/U^2*W*T)+3*B^3*(E/U^2*W*T)+
      B^3*(E/U^2*W*T)+B^3*(E/U^2*W*T) := by gcongr
    _ = _ := by ring

end CriticalCollapse.RiEps
