module

public import CriticalCollapse.Proofs.BpChainB.LinearisationAlgebra

@[expose] public section
namespace CriticalCollapse.BpChainB

/-- BP-PERT-a#du-phi,: exact telescoping
of the scalar-wave integrand so that every undifferenced theta is background.
The radii are positive, as follows from K2 and G0 in the source application. -/
theorem scalar_wave_telescope {rl r ul u vl v tl t : ℝ}
    (hrl : rl ≠ 0) (hr : r ≠ 0) :
    ul*vl*tl/rl-u*v*t/r =
      rl⁻¹*ul*vl*(tl-t)+t*((rl⁻¹-r⁻¹)*ul*vl+r⁻¹*(ul-u)*vl+r⁻¹*u*(vl-v)) := by
  field_simp
  <;> ring

/-- BP-PERT-a#du-phi,: the complete
four-term pointwise estimate for the actual scalar-wave integrand.
No product difference or inverse-radius bound is assumed as a premise. -/
theorem scalar_wave_integrand_le {rl r ul u vl v tl t z e : ℝ}
    (hz : 0 < z) (hrl : z/2 ≤ rl) (hr : z/2 ≤ r)
    (hul : |ul| ≤ 1) (hu : |u| ≤ 1) (hvl : 0 ≤ vl) (hve : vl ≤ e/2) :
    |ul*vl*tl/rl-u*v*t/r| ≤
      e/z*|tl-t| + |t| *((2*e/z^2)*|rl-r|+(e/z)*|ul-u|+(2/z)*|vl-v|) := by
  have hrl0 : 0 < rl := (by positivity : 0 < z/2).trans_le hrl
  have hr0 : 0 < r := (by positivity : 0 < z/2).trans_le hr
  have he : 0 ≤ e := by linarith only [hvl,hve]
  have hil : rl⁻¹ ≤ 2/z := by
    have hh := (inv_le_inv₀ hrl0 (by positivity : 0 < z/2)).mpr hrl
    simpa only [inv_div,inv_inv] using hh
  have hi : r⁻¹ ≤ 2/z := by
    have hh := (inv_le_inv₀ hr0 (by positivity : 0 < z/2)).mpr hr
    simpa only [inv_div,inv_inv] using hh
  have hid : |rl⁻¹-r⁻¹| = |rl-r|/(rl*r) := by
    rw [inv_sub_inv hrl0.ne' hr0.ne',abs_div,abs_sub_comm,abs_of_pos (mul_pos hrl0 hr0)]
  have hprod : z^2/4 ≤ rl*r := by nlinarith only [mul_le_mul hrl hr (by positivity : 0 ≤ z/2) hrl0.le]
  have hird : |rl⁻¹-r⁻¹| ≤ (4/z^2)*|rl-r| := by
    rw [hid]
    calc
      _ ≤ |rl-r|/(z^2/4) := div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hprod
      _ = _ := by ring
  have hA : |rl⁻¹*ul*vl| ≤ e/z := by
    rw [abs_mul,abs_mul,abs_of_pos (inv_pos.mpr hrl0),abs_of_nonneg hvl]
    have hh := mul_le_mul (mul_le_mul hil hul (abs_nonneg _) (by positivity : 0 ≤ 2/z)) hve hvl (by positivity : 0 ≤ (2/z)*1)
    simp only [div_eq_mul_inv] at hh ⊢
    nlinarith only [hh]
  have hB : |(rl⁻¹-r⁻¹)*ul*vl| ≤ (2*e/z^2)*|rl-r| := by
    rw [abs_mul,abs_mul,abs_of_nonneg hvl]
    have hh := mul_le_mul (mul_le_mul hird hul (abs_nonneg _) (by positivity : 0 ≤ (4/z^2)*|rl-r|)) hve hvl (by positivity : 0 ≤ (4/z^2)*|rl-r| *1)
    simp only [div_eq_mul_inv] at hh ⊢
    nlinarith only [hh]
  have hC : |r⁻¹*(ul-u)*vl| ≤ (e/z)*|ul-u| := by
    rw [abs_mul,abs_mul,abs_of_pos (inv_pos.mpr hr0),abs_of_nonneg hvl]
    have hh := mul_le_mul (mul_le_mul_of_nonneg_right hi (abs_nonneg (ul-u))) hve hvl (by positivity : 0 ≤ (2/z)*|ul-u|)
    simp only [div_eq_mul_inv] at hh ⊢
    nlinarith only [hh]
  have hD : |r⁻¹*u*(vl-v)| ≤ (2/z)*|vl-v| := by
    rw [abs_mul,abs_mul,abs_of_pos (inv_pos.mpr hr0)]
    have hh := mul_le_mul hi hu (abs_nonneg _) (by positivity : 0 ≤ 2/z)
    have hh' := mul_le_mul_of_nonneg_right hh (abs_nonneg (vl-v))
    nlinarith only [hh']
  rw [scalar_wave_telescope hrl0.ne' hr0.ne']
  calc
    _ ≤ |rl⁻¹*ul*vl*(tl-t)| + |t*((rl⁻¹-r⁻¹)*ul*vl+r⁻¹*(ul-u)*vl+r⁻¹*u*(vl-v))| := abs_add_le _ _
    _ ≤ (e/z)*|tl-t| + |t| *((2*e/z^2)*|rl-r|+(e/z)*|ul-u|+(2/z)*|vl-v|) := by
      rw [abs_mul (rl⁻¹*ul*vl) (tl-t),abs_mul t ((rl⁻¹-r⁻¹)*ul*vl+r⁻¹*(ul-u)*vl+r⁻¹*u*(vl-v))]
      apply add_le_add (mul_le_mul_of_nonneg_right hA (abs_nonneg _))
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact (abs_add_three _ _ _).trans (add_le_add (add_le_add hB hC) hD)

end CriticalCollapse.BpChainB
