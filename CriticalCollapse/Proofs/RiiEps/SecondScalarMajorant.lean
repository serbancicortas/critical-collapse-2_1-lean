module

public import CriticalCollapse.Proofs.RiiOwnerB.SecondScalarMajorant

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set

/-- Graph node STRIP2-G, G3 (STRIP2-CLOSE sections 4.2 and 4.4):
the differentiated scalar source is bounded using only first scalar,
first radius and second radius rows. The mixed derivative estimate is
derived from the exact scalar wave equation inside this proof. -/
theorem second_scalar_algebra_majorant {U r ru rv rvv pu pv puv C D P R2 : ℝ}
    (hU : 0 < U) (hC : 1 ≤ C) (hD : 0 ≤ D) (hP : 0 ≤ P) (hR2 : 0 ≤ R2)
    (hr : U/4 ≤ r) (hru : |ru| ≤ C) (hrv : |rv| ≤ C*D)
    (hrr : |rvv| ≤ C*R2) (hpu : |pu| ≤ C*U^(-(1 : ℝ)))
    (hpv : |pv| ≤ C*P) (hwave : 2*r*puv = -ru*pv-rv*pu) :
    |-(rv^2*pu)/(4*r*Real.sqrt r)+rvv*pu/(2*Real.sqrt r)+rv*puv/(2*Real.sqrt r)| ≤
      4*C^3*(R2*U^(-(3/2) : ℝ)+D*P*U^(-(3/2) : ℝ)+D^2*U^(-(5/2) : ℝ)) := by
  have hC0 : 0 ≤ C := by linarith
  have hr0 : 0 < r := (by positivity : 0 < U/4).trans_le hr
  have hs0 : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr0
  have hInv : 1/(2*r) ≤ 2*U^(-(1 : ℝ)) := by
    calc
      _ ≤ 1/(U/2) := one_div_le_one_div_of_le (by positivity) (by linarith)
      _ = _ := by rw [Real.rpow_neg_one]; field_simp
  have hprod1 : |ru*pv| ≤ C^2*P := by
    rw [abs_mul]
    convert mul_le_mul hru hpv (abs_nonneg _) hC0 using 1 <;> ring
  have hprod2 : |rv*pu| ≤ C^2*D*U^(-(1 : ℝ)) := by
    rw [abs_mul]
    convert mul_le_mul hrv hpu (abs_nonneg _) (mul_nonneg hC0 hD) using 1 <;> ring
  have hnum : |-ru*pv-rv*pu| ≤ C^2*(P+D*U^(-(1 : ℝ))) := by
    rw [neg_mul]
    have hh := abs_sub (-ru*pv) (rv*pu)
    rw [neg_mul,abs_neg] at hh
    nlinarith only [hh,hprod1,hprod2]
  have he : puv = (-ru*pv-rv*pu)/(2*r) := by
    apply (eq_div_iff (by positivity : 2*r ≠ 0)).mpr
    linarith only [hwave]
  have hmixed : |puv| ≤ 2*C^2*(P*U^(-(1 : ℝ))+D*U^(-(2 : ℝ))) := by
    rw [he,abs_div,abs_of_pos (by positivity : 0 < 2*r),div_eq_mul_one_div]
    have hh := mul_le_mul hnum hInv (by positivity : 0 ≤ 1/(2*r))
      (by positivity : 0 ≤ C^2*(P+D*U^(-(1 : ℝ))))
    apply hh.trans_eq
    have hi : U^(-(1 : ℝ))*U^(-(1 : ℝ)) = U^(-(2 : ℝ)) := by
      rw [← Real.rpow_add hU]; norm_num
    calc
      _ = 2*C^2*(P*U^(-(1 : ℝ))+D*(U^(-(1 : ℝ))*U^(-(1 : ℝ)))) := by ring
      _ = _ := by rw [hi]
  have hroot := RiiOwnerB.inverse_sqrt_radius_le hU hr
  have hroot3 := RiiOwnerB.inverse_radius_three_halves_le hU hr
  have hterm1 : |-(rv^2*pu)/(4*r*Real.sqrt r)| ≤ 2*C^3*D^2*U^(-(5/2) : ℝ) := by
    rw [abs_div,abs_neg,abs_mul,abs_pow,abs_of_pos (by positivity : 0 < 4*r*Real.sqrt r),
      div_eq_mul_one_div]
    have hh1 := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hrv 2) hpu
      (abs_nonneg _) (by positivity : 0 ≤ (C*D)^2)
    have hh := mul_le_mul hh1 hroot3 (by positivity : 0 ≤ 1/(4*r*Real.sqrt r))
      (by positivity : 0 ≤ (C*D)^2*(C*U^(-(1 : ℝ))))
    apply hh.trans_eq
    have hi : U^(-(1 : ℝ))*U^(-(3/2) : ℝ) = U^(-(5/2) : ℝ) := by
      rw [← Real.rpow_add hU]; norm_num
    calc
      _ = 2*C^3*D^2*(U^(-(1 : ℝ))*U^(-(3/2) : ℝ)) := by ring
      _ = _ := by rw [hi]
  have hterm2 : |rvv*pu/(2*Real.sqrt r)| ≤ C^2*R2*U^(-(3/2) : ℝ) := by
    rw [abs_div,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.sqrt r),div_eq_mul_one_div]
    have hh1 := mul_le_mul hrr hpu (abs_nonneg _) (mul_nonneg hC0 hR2)
    have hh := mul_le_mul hh1 hroot (by positivity : 0 ≤ 1/(2*Real.sqrt r))
      (by positivity : 0 ≤ C*R2*(C*U^(-(1 : ℝ))))
    apply hh.trans_eq
    have hi : U^(-(1 : ℝ))*U^(-(1/2) : ℝ) = U^(-(3/2) : ℝ) := by
      rw [← Real.rpow_add hU]; norm_num
    calc
      _ = C^2*R2*(U^(-(1 : ℝ))*U^(-(1/2) : ℝ)) := by ring
      _ = _ := by rw [hi]
  have hterm3 : |rv*puv/(2*Real.sqrt r)| ≤
      2*C^3*(D*P*U^(-(3/2) : ℝ)+D^2*U^(-(5/2) : ℝ)) := by
    rw [abs_div,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.sqrt r),div_eq_mul_one_div]
    have hh1 := mul_le_mul hrv hmixed (abs_nonneg _) (mul_nonneg hC0 hD)
    have hh := mul_le_mul hh1 hroot (by positivity : 0 ≤ 1/(2*Real.sqrt r))
      (by positivity : 0 ≤ C*D*(2*C^2*(P*U^(-(1 : ℝ))+D*U^(-(2 : ℝ)))))
    apply hh.trans_eq
    have hi1 : U^(-(1 : ℝ))*U^(-(1/2) : ℝ) = U^(-(3/2) : ℝ) := by
      rw [← Real.rpow_add hU]; norm_num
    have hi2 : U^(-(2 : ℝ))*U^(-(1/2) : ℝ) = U^(-(5/2) : ℝ) := by
      rw [← Real.rpow_add hU]; norm_num
    calc
      _ = 2*C^3*(D*P*(U^(-(1 : ℝ))*U^(-(1/2) : ℝ))+
          D^2*(U^(-(2 : ℝ))*U^(-(1/2) : ℝ))) := by ring
      _ = _ := by rw [hi1,hi2]
  have hCC : C^2 ≤ C^3 := by nlinarith [mul_nonneg (sq_nonneg C) (show 0 ≤ C-1 by linarith)]
  have hterm2' := hterm2.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hCC hR2) (Real.rpow_nonneg hU.le _))
  have htri := (abs_add_le (-(rv^2*pu)/(4*r*Real.sqrt r)+rvv*pu/(2*Real.sqrt r))
    (rv*puv/(2*Real.sqrt r))).trans (add_le_add
      (abs_add_le (-(rv^2*pu)/(4*r*Real.sqrt r)) (rvv*pu/(2*Real.sqrt r))) le_rfl)
  have hrest : 0 ≤ C^3*(3*(R2*U^(-(3/2) : ℝ))+2*(D*P*U^(-(3/2) : ℝ))) := by positivity
  nlinarith only [htri,hterm1,hterm2',hterm3,hrest]

end CriticalCollapse.RiiEps
