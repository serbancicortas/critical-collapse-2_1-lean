module

public import CriticalCollapse.Proofs.RrChainA.AmendedThresholds

@[expose] public section
namespace CriticalCollapse.RrChainA
open NCData

/-- Graph node R63B-5(a),(b),(d), pointwise algebra
(RR-63B-STEPS L180–183): the two improved first-derivative estimates
give the sharp positive intervals and both background-weight errors.
The gap-to-background loss is the single absolute factor nine. These
analytic inputs remain to be supplied by the full R63B-3 export. -/
theorem r63b5_pointwiseConsequences_of_estimates
    {pv pu gap r U X c eps C : ℝ}
    (hC : 0 ≤ C) (hgap : 0 ≤ gap) (hgapU : gap ≤ U) (hU : 0 ≤ U)
    (hbg : gap/3 ≤ r) (hX : 1 ≤ X) (he0 : 0 ≤ eps) (he1 : eps ≤ 1)
    (hp : |pv-1/2| ≤ (1/6 : ℝ))
    (hpW : |pv-1/2| ≤ C*(gap^2*X^((cEps c eps)^2)))
    (hqW : |pu+1/2| ≤ C*min (gap^2*X^((cEps c eps)^2)) (gap*U))
    (hsmall : C*U^2 ≤ (1/4 : ℝ)) :
    ((1/3 : ℝ) ≤ pv ∧ pv ≤ 3/4) ∧
    ((1/4 : ℝ) ≤ pv ∧ pv ≤ 3/4) ∧
    ((1/4 : ℝ) ≤ -pu ∧ -pu ≤ 3/4) ∧
    |pv-1/2| ≤ (9*C)*(r^2*X^((cEps c eps)^2)) ∧
    (9*C)*(r^2*X^((cEps c eps)^2)) ≤ (9*C)*(r^2*X^(c^2)) ∧
    |pu+1/2| ≤ (9*C)*min (r^2*X^((cEps c eps)^2)) (r*U) := by
  have hp0 := (abs_le.mp hp).1
  have hp1 := (abs_le.mp hp).2
  have hqsmall : |pu+1/2| ≤ (1/4 : ℝ) := by
    calc
      _ ≤ C*min (gap^2*X^((cEps c eps)^2)) (gap*U) := hqW
      _ ≤ C*(gap*U) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC
      _ ≤ C*U^2 := by
        have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hgapU hU) hC
        nlinarith only [hh]
      _ ≤ _ := hsmall
  have hw := r63b5_gapWeightConversion (c := c) hgap hbg hU hX he0 he1
  refine ⟨⟨by linarith only [hp0],by linarith only [hp1]⟩,
    ⟨by linarith only [hp0],by linarith only [hp1]⟩,
    Rrx294.r63b5_duInterval hqsmall,?_,?_,?_⟩
  · exact hpW.trans (by
      have hh := mul_le_mul_of_nonneg_left hw.1 hC
      nlinarith only [hh])
  · exact mul_le_mul_of_nonneg_left hw.2.2 (by positivity)
  · exact hqW.trans (by
      have hh := mul_le_mul_of_nonneg_left hw.2.1 hC
      nlinarith only [hh])

/-- Graph node R63B-5(a),(b), uniform smallness with the literal
source derivative-error threshold (RR-63B-STEPS L180–181): one U,
fixed before c and epsilon, makes the outgoing error at most 1/6 and
the incoming quadratic error at most 1/4. -/
theorem r63b5_uniformErrorSmallness {n : ℕ} (hn : 4 ≤ n)
    {C : ℝ} (hC : 0 < C) :
    ∃ U > 0, U ≤ 1 ∧ ∀ c eps x : ℝ,
      c^2 = 1-1/(2*(n : ℝ)) → 0 ≤ eps → eps ≤ 1/16 → 0 < x → x ≤ U →
      C*x^(2-alphaEps c eps) ≤ (1/6 : ℝ) ∧ C*x^2 ≤ (1/4 : ℝ) := by
  obtain ⟨U,hU,hU1,H⟩ := r63b5_uniformSmallness hn (show 0 < 6*C by positivity)
  refine ⟨U,hU,hU1,?_⟩
  intro c eps x hc he0 he1 hx hcut
  have hh := H c eps x hc he0 he1 hx hcut
  have hlog : Real.log (3/2) ≤ 1 := by
    have he := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3/2)
    linarith only [he]
  constructor
  · nlinarith only [hh.1,hlog]
  · have hp : 0 ≤ C*x^2 := by positivity
    nlinarith only [hh.2,hp]

end CriticalCollapse.RrChainA
