module

public import Mathlib

@[expose] public section

namespace CriticalCollapse.RiiEps

/-- The inverse chart factor dV^epsilon/dV of source L.2585 and review
C-BG (L.141–146), written in the integer-n V chart. With
b=(2n-1)epsilon(2-epsilon), n/n_epsilon=1+b and
|v|^(c^2 epsilon(2-epsilon))=|V|^b. -/
noncomputable def firstChartFactor (n eps V : ℝ) : ℝ :=
  (1+(2*n-1)*eps*(2-eps))*(-V)^((2*n-1)*eps*(2-eps))

/-- Graph node RIIE1-CIN (review C-BG): the actual coordinate factor,
with its source n_epsilon and v=-|V|^(2n), has the claimed closed form. -/
theorem first_chart_factor_formula {n eps V : ℝ} (hn : 4 ≤ n) (hV : V < 0) :
    firstChartFactor n eps V =
      n/(1/(2*(1-(1-eps)^2*(1-1/(2*n))))) *
        |-(-V)^(2*n)|^((1-1/(2*n))*eps*(2-eps)) := by
  have hn0 : n ≠ 0 := by linarith
  have ht : 0 < -V := by linarith
  have hcoeff : n/(1/(2*(1-(1-eps)^2*(1-1/(2*n))))) =
      1+(2*n-1)*eps*(2-eps) := by
    field_simp [hn0]
    <;> ring
  have hexp : 2*n*((1-1/(2*n))*eps*(2-eps)) = (2*n-1)*eps*(2-eps) := by
    field_simp [hn0]
    <;> ring
  rw [hcoeff,abs_neg,abs_of_pos (Real.rpow_pos_of_pos ht _),
    ← Real.rpow_mul ht.le,hexp]
  rfl

/-- Graph node RIIE1-CIN (review C-BG): the two mu bounds follow from
the source factor itself, uniformly all the way to V=0. In particular the
logarithmic bound is proved rather than supplied as an independent input. -/
theorem first_chart_factor_bounds {n eps V : ℝ} (hn : 4 ≤ n)
    (heps : 0 ≤ eps) (heps1 : eps ≤ 1) (hV1 : -1 ≤ V) (hV : V < 0) :
    0 < firstChartFactor n eps V ∧
    |firstChartFactor n eps V| ≤ 4*n+1 ∧
    |firstChartFactor n eps V-1| ≤ (4*n+1)*eps*(1-Real.log (-V)) := by
  let b := (2*n-1)*eps*(2-eps)
  have ht : 0 < -V := by linarith
  have ht1 : -V ≤ 1 := by linarith
  have hc : 0 ≤ 2*n-1 := by linarith
  have he2 : 0 ≤ 2-eps := by linarith
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hbsize : b ≤ (4*n+1)*eps := by
    dsimp [b]
    have hh : (2*n-1)*eps*(2-eps) ≤ (2*n-1)*eps*2 :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith
  have hl : Real.log (-V) ≤ 0 := Real.log_nonpos ht.le ht1
  have hx : (-V)^b ≤ 1 := by
    simpa using Real.rpow_le_rpow ht.le ht1 hb
  have hx0 : 0 < (-V)^b := Real.rpow_pos_of_pos ht _
  have hm : 0 < firstChartFactor n eps V := by
    change 0 < (1+b)*(-V)^b
    positivity
  have hone : 1-(-V)^b ≤ -(b*Real.log (-V)) := by
    have hh := Real.add_one_le_exp (Real.log (-V)*b)
    rw [Real.rpow_def_of_pos ht]
    nlinarith
  have habs : |firstChartFactor n eps V-1| ≤ b*(1-Real.log (-V)) := by
    change |(1+b)*(-V)^b-1| ≤ _
    apply abs_le.mpr
    constructor
    · nlinarith [mul_nonneg hb hx0.le]
    · nlinarith [mul_le_mul_of_nonneg_left hx hb,mul_nonpos_of_nonneg_of_nonpos hb hl]
  refine ⟨hm,?_,habs.trans (mul_le_mul_of_nonneg_right hbsize (by linarith))⟩
  rw [abs_of_pos hm]
  change (1+b)*(-V)^b ≤ 4*n+1
  have hbetter : b ≤ 4*n-2 := by
    dsimp [b]
    calc
      _ ≤ (2*n-1)*eps*2 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ (2*n-1)*1*2 := by gcongr
      _ = 4*n-2 := by ring
  nlinarith [mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 1+b)]

/-- Graph node RIIE1-CIN (source L.2585): the physical derivative
identity is algebraic once P is expressed using the source chart factor.
No independent transport or chain-rule identity is assumed. -/
theorem first_chart_difference_identity {n eps V e b : ℝ} (hn : 4 ≤ n)
    (heps : 0 ≤ eps) (heps1 : eps ≤ 1) (hV1 : -1 ≤ V) (hV : V < 0) :
    e-(1-eps)*b = firstChartFactor n eps V*
      ((firstChartFactor n eps V)⁻¹*e-(1-eps)*b)+
      (1-eps)*(firstChartFactor n eps V-1)*b := by
  have hm := (first_chart_factor_bounds hn heps heps1 hV1 hV).1.ne'
  field_simp [hm]
  <;> ring

end CriticalCollapse.RiiEps
