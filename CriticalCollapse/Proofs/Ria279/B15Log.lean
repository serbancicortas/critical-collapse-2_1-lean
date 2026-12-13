module

public import CriticalCollapse.Proofs.Rij276.LapseIdentity

@[expose] public section
namespace CriticalCollapse.Ria279

/-- Graph node RIB-B15, Step 5 (RI-GAPS-B L157–161): positive
lapses bounded by M have difference at most M times their log difference.
This proves the source exponential comparison using its H-Omega bound. -/
theorem ribB15_lapse_of_log {x y M : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxM : x ≤ M) (hyM : y ≤ M) :
    |x-y| ≤ M*|Real.log x-Real.log y| := by
  have step {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : b ≤ a) (haM : a ≤ M) :
      a-b ≤ M*(Real.log a-Real.log b) := by
    have hh := Real.log_le_sub_one_of_pos (div_pos hb ha)
    rw [Real.log_div hb.ne' ha.ne'] at hh
    have hm := mul_le_mul_of_nonneg_left hh ha.le
    have he : a*(b/a-1) = b-a := by field_simp
    rw [he] at hm
    have hl : 0 ≤ Real.log a-Real.log b := sub_nonneg.mpr (Real.log_le_log hb hab)
    have hbound := mul_le_mul_of_nonneg_right haM hl
    nlinarith only [hm,hbound]
  rcases le_total y x with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hy h))]
    exact step hx hy h hxM
  · rw [abs_sub_comm x y,abs_sub_comm (Real.log x) (Real.log y),
      abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hx h))]
    exact step hy hx h hyM

/-- Graph node RIB-B15, Step 5 (RI-GAPS-B L157–161): multiplication
by the background lapse weight gives precisely the displayed B15b powers. -/
theorem ribB15_lapse_weight {U V d : ℝ} (hU : 0 < U) (hV : 0 < V) :
    (U/V)^d*(U^(d+1/2)*V^(-d+1/2)) = U^(2*d+1/2)*V^(-2*d+1/2) := by
  rw [Real.div_rpow hU.le hV.le,div_eq_mul_inv (U^d) (V^d),← Real.rpow_neg hV.le]
  calc
    _ = (U^d*U^(d+1/2))*(V^(-d)*V^(-d+1/2)) := by ring
    _ = _ := by rw [← Real.rpow_add hU,← Real.rpow_add hV]; congr 2 <;> ring

end CriticalCollapse.Ria279
