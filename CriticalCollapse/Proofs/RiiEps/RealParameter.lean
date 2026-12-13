module

public import Mathlib

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set

/-- Graph node RIIE1-TRERUN:
the full real-m interval stays above 3.98 and does not require an integer m. -/
theorem real_parameter_lower {n m : ℝ} (hn : 4 ≤ n) (hm : n-0.02 ≤ m) :
    (199/50 : ℝ) ≤ m := by linarith

/-- Graph node RIIE1-TRERUN, real exponent identities:
the parameter identities used in the bulk rerun hold for every positive real m. -/
theorem real_parameter_identities {m : ℝ} (hm : 0 < m) :
    let a := 1-1/(2*m)
    let alpha := a*(a+1)
    4*m*(1-a) = 2 ∧
    2*m*(2-alpha) = a+2 ∧
    (2-alpha)*(2*m-1) = alpha+a ∧
    a+1+alpha = (1+a)^2 ∧
    4*m-2-4*m*a = 0 := by
  dsimp
  constructor
  · field_simp; ring
  constructor
  · field_simp; ring
  constructor
  · field_simp; ring
  constructor
  · ring
  · field_simp; ring

/-- Graph node RIIE1-TRERUN:
two positivity conditions in the reviewed c-proof have uniform real-m margins. -/
theorem real_parameter_margins {m : ℝ} (hm : (199/50 : ℝ) ≤ m) :
    (1/2 : ℝ) ≤ (4*m^2-7*m+1)/(4*m^2) ∧
    (1/8 : ℝ) ≤ (4*m^2-13*m+2)/(4*m^2) := by
  have hm0 : 0 < m := by linarith
  have hd : 0 < 4*m^2 := by positivity
  constructor
  · apply (le_div_iff₀ hd).mpr
    nlinarith [sq_nonneg (m-199/50)]
  · apply (le_div_iff₀ hd).mpr
    nlinarith [sq_nonneg (m-199/50)]

/-- Graph node RIIE1-TRERUN, negative-chart smoothness:
all real powers of -V are smooth away from V=0; integrality is unnecessary there. -/
theorem negative_power_smooth (p : ℝ) :
    ContDiffOn ℝ ⊤ (fun V : ℝ => (-V) ^ p) (Iio 0) := by
  exact contDiffOn_id.neg.rpow_const_of_ne (fun V hV => ne_of_gt (neg_pos.mpr hV))

/-- Graph node RIIE1-TRERUN:
the noninteger power coordinate is smooth on every closed negative strip. -/
theorem negative_chart_smooth (m VLeft VRight : ℝ) (hV : VRight < 0) :
    ContDiffOn ℝ ⊤ (fun V : ℝ => -((-V) ^ (1/(2*m)))) (Icc VLeft VRight) := by
  exact (negative_power_smooth (1/(2*m))).neg.mono (fun V hV' => hV'.2.trans_lt hV)

end CriticalCollapse.RiiEps
