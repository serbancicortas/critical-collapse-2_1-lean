module

public import CriticalCollapse.Proofs.Rrx294.Positivity
public import CriticalCollapse.Proofs.Riabc272.Threshold

@[expose] public section
namespace CriticalCollapse.RrChainA
open NCData Riabc272

/-- Graph node R63B-5(a),(b), common smallness (RR-63B-STEPS L180–181):
the source exponent has a fixed positive margin, so one cone cutoff works
for every epsilon and either sign of c. The coefficient is fixed before
the varying parameters; this analytic lemma does not assume R63B-3. -/
theorem r63b5_uniformSmallness {n : ℕ} (hn : 4 ≤ n) {C : ℝ} (hC : 0 < C) :
    ∃ U > 0, U ≤ 1 ∧ ∀ c eps x : ℝ,
      c^2 = 1-1/(2*(n : ℝ)) → 0 ≤ eps → eps ≤ 1/16 → 0 < x → x ≤ U →
      C*x^(2-alphaEps c eps) ≤ Real.log (3/2) ∧ C*x^2 ≤ 1/4 := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by positivity
  have hb : 0 < 1/(n : ℝ) := one_div_pos.mpr hn0
  have hlog : 0 < Real.log (3/2) := Real.log_pos (by norm_num)
  let UL := (1/(C/Real.log (3/2)))^(1/(1/(n : ℝ)))
  let US := (1/(4*C))^((1:ℝ)/2)
  let U := min 1 (min UL US)
  have hU : 0 < U := lt_min zero_lt_one
    (lt_min (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos (by positivity) _))
  refine ⟨U,hU,min_le_left _ _,?_⟩
  intro c eps x hc he0 he1 hx hcut
  have hc0 : (7/8 : ℝ) ≤ c^2 := by
    have hh : 1/(2*(n : ℝ)) ≤ 1/8 := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [hnR]
    rw [hc]
    linarith only [hh]
  have hc1 : c^2 < 1 := by rw [hc]; linarith [one_div_pos.mpr (show 0 < 2*(n : ℝ) by positivity)]
  have hshift := (Rrx294.rrP_parameterShifts hc0 hc1 he0 he1).2.2.2.2.2.1
  have hrel : 1/(n : ℝ) = 2*(1-c^2) := by rw [hc]; field_simp; ring
  have hmargin : 1/(n : ℝ) ≤ 2-alphaEps c eps := by
    rw [hrel]
    nlinarith [mul_nonneg (sq_nonneg c) (sub_nonneg.mpr hc1.le)]
  have hpower : x^(2-alphaEps c eps) ≤ x^(1/(n : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge hx (hcut.trans (min_le_left _ _)) hmargin
  have hL := riaBc_power_cutoff (div_pos hC hlog) hb hx.le
    (hcut.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hS := riaBc_power_cutoff (show 0 < 4*C by positivity) (by norm_num : (0:ℝ) < 2) hx.le
    (hcut.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hbound : C*x^(1/(n : ℝ)) ≤ Real.log (3/2) := by
    have hh : (C*x^(1/(n : ℝ)))/Real.log (3/2) ≤ 1 := by
      simpa only [div_mul_eq_mul_div] using hL
    exact (div_le_iff₀ hlog).mp hh |>.trans_eq (one_mul _)
  refine ⟨(mul_le_mul_of_nonneg_left hpower hC.le).trans hbound,?_⟩
  norm_num at hS
  nlinarith only [hS]

/-- Graph node R63B-5(d), source gap-to-background conversion
(RR-63B-STEPS L132,L183): the closed lower background radius bound
converts both improved gap weights at once, including the minimum.
The fixed numerical loss is nine and is independent of epsilon. -/
theorem r63b5_gapWeightConversion {gap r u X c eps : ℝ}
    (hgap : 0 ≤ gap) (hbg : gap/3 ≤ r) (hu : 0 ≤ u)
    (hX : 1 ≤ X) (he0 : 0 ≤ eps) (he1 : eps ≤ 1) :
    gap^2*X^((cEps c eps)^2) ≤ 9*(r^2*X^((cEps c eps)^2)) ∧
    min (gap^2*X^((cEps c eps)^2)) (gap*u) ≤
      9*min (r^2*X^((cEps c eps)^2)) (r*u) ∧
    r^2*X^((cEps c eps)^2) ≤ r^2*X^(c^2) := by
  have hr : 0 ≤ r := by linarith only [hgap,hbg]
  have hsq : gap^2 ≤ 9*r^2 := by nlinarith only [hgap,hbg,hr]
  have hp : 0 ≤ X^((cEps c eps)^2) := Real.rpow_nonneg (by linarith) _
  have hW := mul_le_mul_of_nonneg_right hsq hp
  have hgu : gap*u ≤ 9*(r*u) := by
    have hh := mul_le_mul_of_nonneg_right (show gap ≤ 9*r by linarith only [hbg,hr]) hu
    nlinarith only [hh]
  refine ⟨by nlinarith only [hW],?_,?_⟩
  · rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 9)]
    exact min_le_min (by nlinarith only [hW]) hgu
  · exact mul_le_mul_of_nonneg_left (Rrx294.r63b5_weightMonotone hX he0 he1) (sq_nonneg r)

end CriticalCollapse.RrChainA
