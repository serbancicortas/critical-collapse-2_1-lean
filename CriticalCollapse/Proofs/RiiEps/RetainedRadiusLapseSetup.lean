module

public import CriticalCollapse.Proofs.RiiEps.PairedProducts

@[expose] public section

namespace CriticalCollapse.RiiEps

/-- RIIE1-D2SHARP (RR-63D-64C1 §3.4): the inverse-square radius
difference retains the full gain of the relative radius error.
This estimates the incoming-loss coefficient of the first linear term. -/
theorem retained_inverse_radius_squared {s C a loss eps r re : ℝ}
    (hs : 0 < s) (hC : 1 ≤ C) (heps : 0 ≤ eps)
    (hr : s/C ≤ r) (hre : s/C ≤ re) (hrMax : r ≤ C*s) (hreMax : re ≤ C*s)
    (hd : |re-r| ≤ C*eps*s^(a+2-loss)) :
    |(re^2)⁻¹| ≤ C^2*s^(-(2 : ℝ)) ∧
      |(re^2)⁻¹-(r^2)⁻¹| ≤ 2*C^6*eps*s^(a-1-loss) := by
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have hmin : 0 < s/C := div_pos hs hC0
  have hr0 : 0 < r := hmin.trans_le hr
  have hre0 : 0 < re := hmin.trans_le hre
  have hden : (s/C)^4 ≤ re^2*r^2 := by
    calc
      _ = (s/C)^2*(s/C)^2 := by ring
      _ ≤ _ := by gcongr
  have hnum : |(r-re)*(r+re)| ≤ 2*C^2*eps*s^(a+2-loss)*s := by
    rw [abs_mul,abs_of_pos (add_pos hr0 hre0),abs_sub_comm r re]
    calc
      _ ≤ (C*eps*s^(a+2-loss))*(C*s+C*s) := by gcongr
      _ = _ := by ring
  constructor
  · rw [abs_of_nonneg (by positivity),Real.rpow_neg hs.le,Real.rpow_two]
    calc
      _ ≤ ((s/C)^2)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ hmin.le hre 2)
      _ = _ := by rw [div_pow, inv_div, div_eq_mul_inv]
  · calc
      _ = |(r-re)*(r+re)|/(re^2*r^2) := by
        have hid : (re^2)⁻¹-(r^2)⁻¹ = (r-re)*(r+re)/(re^2*r^2) := by
          field_simp [hr0.ne',hre0.ne']
          ring
        rw [hid,abs_div,abs_of_pos (by positivity : 0 < re^2*r^2)]
      _ ≤ (2*C^2*eps*s^(a+2-loss)*s)/((s/C)^4) :=
        (div_le_div_of_nonneg_right hnum (by positivity)).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
      _ = _ := by
        rw [show a+2-loss = (a-1-loss)+3 by ring,Real.rpow_add hs]
        rw [show s^(3 : ℝ) = s^3 by norm_num]
        field_simp [hs.ne',hC0.ne']

/-- RIIE1-D2SHARP (RR-63D-64C1 §3.4): the two radius-squared
lapse factors are capped and their difference carries only the
incoming loss. The cap comes from the background lapse bound. -/
theorem retained_capped_radius_lapse {s C a loss eps cap r re g ge : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) (hC : 1 ≤ C) (ha : -1 ≤ a)
    (he0 : 0 ≤ eps) (hc : 0 ≤ cap)
    (hr : |r| ≤ C*s) (hre : |re| ≤ C*s) (hg : |g| *s^2 ≤ C*cap)
    (hd : |re-r| ≤ C*eps*s^(a+2-loss))
    (hgd : |ge-g| ≤ C*eps*s^(-loss)*|g|)
    (hsize : |ge| ≤ C*|g|) :
    |g*r^2| ≤ C^5*cap ∧ |ge*re^2| ≤ C^5*cap ∧
      |ge*re^2-g*r^2| ≤ 3*C^5*eps*s^(-loss)*cap := by
  have hC0 : 0 ≤ C := by linarith
  have hC35 : C^3 ≤ C^5 := pow_le_pow_right₀ hC (by norm_num)
  have hC45 : C^4 ≤ C^5 := pow_le_pow_right₀ hC (by norm_num)
  have hR : |re-r| ≤ C*eps*s^(-loss)*s := by
    apply hd.trans
    calc
      _ ≤ C*eps*s^(1-loss) := by
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge hs hs1 (by linarith)) (by positivity)
      _ = _ := by
        rw [show 1-loss = -loss+1 by ring,Real.rpow_add_one hs.ne']
        ring
  have hE : |ge| *s^2 ≤ C^2*cap := by
    calc
      _ ≤ (C*|g|)*s^2 := by gcongr
      _ ≤ _ := by
        simpa only [mul_assoc,pow_two] using mul_le_mul_of_nonneg_left hg hC0
  have hP2 : |re^2-r^2| ≤ 2*C^2*eps*s^(-loss)*s^2 := by
    rw [show re^2-r^2 = (re-r)*(re+r) by ring,abs_mul]
    calc
      _ ≤ (C*eps*s^(-loss)*s)*(|re|+ |r|) := by
        gcongr
        exact abs_add_le re r
      _ ≤ (C*eps*s^(-loss)*s)*(C*s+C*s) := by gcongr
      _ = _ := by ring
  have hbase : |g*r^2| ≤ C^3*cap := by
    rw [abs_mul,abs_pow]
    calc
      _ ≤ |g| *(C*s)^2 := by gcongr
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_left hg (show 0 ≤ C^2 by positivity)
        nlinarith only [hh]
  have hpert : |ge*re^2| ≤ C^4*cap := by
    rw [abs_mul,abs_pow]
    calc
      _ ≤ |ge| *(C*s)^2 := by gcongr
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_left hE (show 0 ≤ C^2 by positivity)
        nlinarith only [hh]
  refine ⟨hbase.trans (mul_le_mul_of_nonneg_right hC35 hc),
    hpert.trans (mul_le_mul_of_nonneg_right hC45 hc),?_⟩
  calc
    _ = |(ge-g)*re^2+g*(re^2-r^2)| := by congr 1; ring
    _ ≤ |ge-g| * |re|^2+ |g| * |re^2-r^2| := by
      rw [← abs_pow,← abs_mul,← abs_mul]
      exact abs_add_le ((ge-g)*re^2) (g*(re^2-r^2))
    _ ≤ (C*eps*s^(-loss)*|g|)*(C*s)^2+ |g| *(2*C^2*eps*s^(-loss)*s^2) := by gcongr
    _ ≤ _ := by
      have h1 := mul_le_mul_of_nonneg_left hg (show 0 ≤ C^3*eps*s^(-loss) by positivity)
      have h2 := mul_le_mul_of_nonneg_left hg (show 0 ≤ 2*C^2*eps*s^(-loss) by positivity)
      have h3 := mul_le_mul_of_nonneg_right hC45 (show 0 ≤ eps*s^(-loss)*cap by positivity)
      have h4 := mul_le_mul_of_nonneg_right hC35 (show 0 ≤ eps*s^(-loss)*cap by positivity)
      nlinarith only [h1,h2,h3,h4]

end CriticalCollapse.RiiEps
