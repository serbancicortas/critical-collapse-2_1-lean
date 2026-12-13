module

public import Mathlib

@[expose] public section

namespace CriticalCollapse.RiiEps

/-- Graph node RIIE2-CIN (review C5; source L.2304, L.2686): an explicit
positive epsilon cutoff turns exponentially thin width into quadratic width. -/
theorem exponential_width {C k eps : ℝ} (hC : 0 ≤ C) (hk : 0 < k)
    (heps : 0 < eps) (he : eps ≤ k^3/(27*(C+1))) :
    C*Real.exp (-k/eps) ≤ eps^2 := by
  have hx : 0 ≤ k/(3*eps) := by positivity
  have hxexp : k/(3*eps) ≤ Real.exp (k/(3*eps)) := by
    linarith [Real.add_one_le_exp (k/(3*eps))]
  have hcube : (k/(3*eps))^3 ≤ Real.exp (k/eps) := by
    calc
      _ ≤ (Real.exp (k/(3*eps)))^3 := pow_le_pow_left₀ hx hxexp 3
      _ = Real.exp (k/eps) := by
        rw [← Real.exp_nat_mul]
        congr 1
        norm_num
        ring
  have hp := mul_le_mul_of_nonneg_right hcube (Real.exp_pos (-k/eps)).le
  rw [← Real.exp_add, show k/eps+-k/eps = 0 by ring, Real.exp_zero] at hp
  have hid : (k/(3*eps))^3 = k^3/(27*eps^3) := by ring
  rw [hid,div_mul_eq_mul_div] at hp
  have hp' : k^3*Real.exp (-k/eps) ≤ 27*eps^3 :=
    by simpa only [one_mul] using (div_le_iff₀ (by positivity : 0 < 27*eps^3)).mp hp
  have he' : 27*(C+1)*eps ≤ k^3 :=
    by simpa only [mul_comm] using (le_div_iff₀ (by positivity : 0 < 27*(C+1))).mp he
  have hmul := mul_le_mul_of_nonneg_right he' (Real.exp_pos (-k/eps)).le
  have hsmall : (C+1)*Real.exp (-k/eps) ≤ eps^2 := by
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < 27*eps)).mp
    nlinarith only [hmul,hp']
  exact (mul_le_mul_of_nonneg_right (by linarith : C ≤ C+1)
    (Real.exp_pos (-k/eps)).le).trans hsmall

/-- Graph node RIIE2-CIN (review C5): the same explicit cutoff supplies
the half-width bound used in the RR-F3 remainder. -/
theorem exponential_half_width {C k eps wEnd : ℝ}
    (hC : 0 ≤ C) (hk : 0 < k) (heps : 0 < eps)
    (he : eps ≤ k^3/(27*(C+1)))
    (hw : |wEnd| ≤ C*Real.exp (-k/eps)) :
    |wEnd| ≤ eps^2 ∧ |wEnd|^((1 : ℝ)/2) ≤ eps := by
  have h := hw.trans (exponential_width hC hk heps he)
  refine ⟨h,?_⟩
  calc
    _ ≤ (eps^2)^((1 : ℝ)/2) := Real.rpow_le_rpow (abs_nonneg _) h (by norm_num)
    _ = eps := by rw [← Real.rpow_natCast,← Real.rpow_mul heps.le]; norm_num

end CriticalCollapse.RiiEps
