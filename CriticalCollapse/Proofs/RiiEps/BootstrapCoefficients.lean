module

public import Mathlib

@[expose] public section

namespace CriticalCollapse.RiiEps

/-- Graph node STRIP2-Z0 (STRIP2-CLOSE section 2.3): a positive
coefficient whose logarithmic relative error is at most one half lies
between one half and twice its comparison coefficient. -/
theorem bootstrap_log_comparison {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hlog : |Real.log (x/y)| ≤ (1/2 : ℝ)) : y/2 ≤ x ∧ x ≤ 2*y := by
  have hhalf : Real.exp (1/2 : ℝ) ≤ 2 := by
    have hh := Real.exp_bound_div_one_sub_of_interval
      (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ) < 1)
    norm_num at hh ⊢
    exact hh
  have hxy : 0 < x/y := div_pos hx hy
  have hupper : x/y ≤ 2 := by
    calc
      x/y = Real.exp (Real.log (x/y)) := (Real.exp_log hxy).symm
      _ ≤ Real.exp (1/2 : ℝ) := Real.exp_le_exp.mpr (abs_le.mp hlog).2
      _ ≤ 2 := hhalf
  have hyx : 0 < y/x := div_pos hy hx
  have hreverse : Real.log (y/x) ≤ (1/2 : ℝ) := by
    rw [Real.log_div hx.ne' hy.ne'] at hlog
    rw [Real.log_div hy.ne' hx.ne']
    linarith [(abs_le.mp hlog).1]
  have hlower : y/x ≤ 2 := by
    calc
      y/x = Real.exp (Real.log (y/x)) := (Real.exp_log hyx).symm
      _ ≤ Real.exp (1/2 : ℝ) := Real.exp_le_exp.mpr hreverse
      _ ≤ 2 := hhalf
  exact ⟨by linarith [(div_le_iff₀ hx).mp hlower], (div_le_iff₀ hy).mp hupper⟩

/-- Graph node STRIP2-Z0 (STRIP2-CLOSE section 2.3(i)): both
logarithmic bootstrap hypotheses transfer the approximate radius derivative
and reciprocal gamma comparisons to the actual fields. The lapse
comparison is proved by multiplication, with no actual-field size premise. -/
theorem bootstrap_geometric_coefficients {B P d rv rvA g gA : ℝ}
    (hB : 1 ≤ B) (hP : 0 < P) (hd : 0 < d)
    (hrv : 0 < rv) (hg : 0 < g)
    (hA : d/B ≤ rvA ∧ rvA ≤ B*d ∧ P/(B*d) ≤ gA ∧ gA ≤ B*P/d)
    (hH3 : |Real.log (g/gA)| ≤ (1/2 : ℝ))
    (hH4 : |Real.log (rv/rvA)| ≤ (1/2 : ℝ)) :
    d/(2*B) ≤ rv ∧ rv ≤ (2*B)*d ∧
    gA/2 ≤ g ∧ g ≤ 2*gA ∧
    P/((2*B)*d) ≤ g ∧ g ≤ (2*B)*P/d ∧
    P/(4*B^2) ≤ g*rv ∧ g*rv ≤ (4*B^2)*P := by
  have hB0 : 0 < B := by linarith
  have hrvA : 0 < rvA := (div_pos hd hB0).trans_le hA.1
  have hgA : 0 < gA := (div_pos hP (mul_pos hB0 hd)).trans_le hA.2.2.1
  obtain ⟨hr0,hr1⟩ := bootstrap_log_comparison hrv hrvA hH4
  obtain ⟨hg0,hg1⟩ := bootstrap_log_comparison hg hgA hH3
  have hrlo : d/(2*B) ≤ rv := by
    have hh := div_le_div_of_nonneg_right hA.1 (by norm_num : (0 : ℝ) ≤ 2)
    have he : d/B/2 = d/(2*B) := by ring
    rw [he] at hh
    exact hh.trans hr0
  have hrhi : rv ≤ (2*B)*d := by linarith [hA.2.1]
  have hglo : P/((2*B)*d) ≤ g := by
    have hh := div_le_div_of_nonneg_right hA.2.2.1 (by norm_num : (0 : ℝ) ≤ 2)
    have he : P/(B*d)/2 = P/((2*B)*d) := by ring
    rw [he] at hh
    exact hh.trans hg0
  have hghi : g ≤ (2*B)*P/d := by
    calc
      g ≤ 2*gA := hg1
      _ ≤ 2*(B*P/d) := mul_le_mul_of_nonneg_left hA.2.2.2 (by norm_num)
      _ = _ := by ring
  have hprodlo := mul_le_mul hglo hrlo (by positivity : 0 ≤ d/(2*B)) hg.le
  have hprodhi := mul_le_mul hghi hrhi hrv.le (by positivity : 0 ≤ (2*B)*P/d)
  have hel : P/((2*B)*d)*(d/(2*B)) = P/(4*B^2) := by field_simp; ring
  have heh : (2*B)*P/d*((2*B)*d) = (4*B^2)*P := by field_simp; ring
  rw [hel] at hprodlo
  rw [heh] at hprodhi
  exact ⟨hrlo,hrhi,hg0,hg1,hglo,hghi,hprodlo,hprodhi⟩

/-- Graph node STRIP2-Z0 (STRIP2-CLOSE section 2.3): bootstrap
smallness is imposed by one positive cone threshold after the coefficients
and exponent are fixed, uniformly over all smaller positive U. -/
theorem bootstrap_coefficient_threshold (M3 M4 q : ℝ) (hq : 0 < q) :
    ∃ U0 > 0, U0 ≤ 1 ∧ ∀ U : ℝ, 0 < U → U ≤ U0 →
      M3*U^q ≤ (1/2 : ℝ) ∧ M4*U^q ≤ (1/2 : ℝ) := by
  let M := max 1 (max |M3| |M4|)
  let U0 := min 1 ((1/(2*M))^(1/q))
  have hM : 1 ≤ M := le_max_left _ _
  have hM0 : 0 < M := by linarith
  have hU0 : 0 < U0 := by dsimp [U0]; positivity
  refine ⟨U0,hU0,min_le_left _ _,?_⟩
  intro U hU hUU
  have hpow : U^q ≤ 1/(2*M) := by
    calc
      U^q ≤ ((1/(2*M))^(1/q))^q := Real.rpow_le_rpow hU.le
        (hUU.trans (min_le_right _ _)) hq.le
      _ = 1/(2*M) := by
        rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1/(2*M))]
        rw [one_div_mul_cancel hq.ne',Real.rpow_one]
  have hh := mul_le_mul_of_nonneg_left hpow hM0.le
  have he : M*(1/(2*M)) = (1/2 : ℝ) := by field_simp
  rw [he] at hh
  have h3 : M3 ≤ M := (le_abs_self M3).trans ((le_max_left _ _).trans (le_max_right _ _))
  have h4 : M4 ≤ M := (le_abs_self M4).trans ((le_max_right _ _).trans (le_max_right _ _))
  exact ⟨(mul_le_mul_of_nonneg_right h3 (by positivity)).trans hh,
    (mul_le_mul_of_nonneg_right h4 (by positivity)).trans hh⟩

end CriticalCollapse.RiiEps
