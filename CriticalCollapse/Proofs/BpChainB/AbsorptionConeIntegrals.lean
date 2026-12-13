module

public import CriticalCollapse.Proofs.BpChainB.ConeSource

@[expose] public section
namespace CriticalCollapse.BpChainB
open Set MeasureTheory

/-- BP-PERT-a#absorption (3.7),:
the four incoming cone integrals used in the single excess contraction.
Their assumptions are the scalar F1/F2/F4/F6 evaluations; they are analytic
inputs to this helper, not fragmented named graph-predecessor hypotheses. -/
theorem absorption_cone_integrals {u0 u L A U s : ℝ} {gamma b x : ℝ → ℝ}
    (hu : u0 ≤ u) (hL : 0 < L) (hA : 0 ≤ A)
    (hgc : ContinuousOn gamma (Icc u0 u)) (hbc : ContinuousOn b (Icc u0 u))
    (hxc : ContinuousOn x (Icc u0 u)) (hx : 0 ≤ x u)
    (hg : ∀ t ∈ Icc u0 u, 0 ≤ gamma t)
    (hF1 : ∀ t ∈ Icc u0 u, Real.exp (-b t)*gamma t ≤ 2*A)
    (hF2 : ∀ t ∈ Icc u0 u, 1 ≤ (L/8)*t^2*gamma t)
    (hF4 : (∫ t in u0..u, t^2*gamma t) = (16/L)*s)
    (hF6a : (∫ t in u0..u, Real.exp (b t)) ≤ U*Real.exp (b u))
    (hF6b : (∫ t in u0..u, gamma t*Real.exp (-b t)) ≤ 2*A*U)
    (hxmono : ∀ t ∈ Icc u0 u, x t ≤ x u) :
    (∫ t in u0..u, gamma t*Real.exp (-b t)) ≤ 4*A*s ∧
    (∫ t in u0..u, t^2*gamma t^2*Real.exp (-b t)) ≤ (32*A/L)*s ∧
    (∫ t in u0..u, gamma t*Real.exp (-b t)*x t) ≤ 2*A*U*x u ∧
    (∫ t in u0..u, gamma t) ≤ 2*A*U*Real.exp (b u) := by
  have hi : IntervalIntegrable (fun t => t^2*gamma t) volume u0 u :=
    (continuousOn_id.pow 2 |>.mul hgc).intervalIntegrable_of_Icc hu
  have hj : IntervalIntegrable (fun t => gamma t*Real.exp (-b t)) volume u0 u :=
    (hgc.mul hbc.neg.rexp).intervalIntegrable_of_Icc hu
  have h2 : (∫ t in u0..u, t^2*gamma t^2*Real.exp (-b t)) ≤ (32*A/L)*s := by
    have hh := intervalIntegral.integral_mono_on hu
      (((continuousOn_id.pow 2).mul (hgc.pow 2)).mul hbc.neg.rexp |>.intervalIntegrable_of_Icc (μ := volume) hu)
      (hi.const_mul (2*A)) (fun t ht => ?_)
    · rw [intervalIntegral.integral_const_mul,hF4] at hh
      dsimp only [Pi.mul_apply,Pi.pow_apply,Pi.neg_apply,id_eq] at hh
      convert hh using 1 <;> ring
    · have hm := mul_le_mul_of_nonneg_left (hF1 t ht) (show 0 ≤ t^2*gamma t by have := hg t ht; positivity)
      dsimp only [Pi.mul_apply,Pi.pow_apply,Pi.neg_apply,id_eq]
      nlinarith only [hm]
  refine ⟨?_,h2,?_,?_⟩
  · have hh := intervalIntegral.integral_mono_on hu hj (hi.const_mul (L*A/4)) (fun t ht => ?_)
    · rw [intervalIntegral.integral_const_mul,hF4] at hh
      have he : (L*A/4)*((16/L)*s) = 4*A*s := by field_simp; ring
      rwa [he] at hh
    · have hm := mul_le_mul_of_nonneg_right (hF2 t ht)
        (show 0 ≤ gamma t*Real.exp (-b t) by have := hg t ht; positivity)
      have hn := mul_le_mul_of_nonneg_left (hF1 t ht) (show 0 ≤ (L/8)*t^2*gamma t by have := hg t ht; positivity)
      nlinarith only [hm,hn]
  · have hh := intervalIntegral.integral_mono_on hu
      ((hgc.mul hbc.neg.rexp).mul hxc |>.intervalIntegrable_of_Icc (μ := volume) hu)
      (hj.mul_const (x u)) (fun t ht =>
        mul_le_mul_of_nonneg_left (hxmono t ht) (mul_nonneg (hg t ht) (Real.exp_pos _).le))
    rw [intervalIntegral.integral_mul_const] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hF6b hx)
  · have hh := intervalIntegral.integral_mono_on hu (hgc.intervalIntegrable_of_Icc (μ := volume) hu)
      (hbc.rexp.intervalIntegrable_of_Icc (μ := volume) hu |>.const_mul (2*A)) (fun t ht => ?_)
    · rw [intervalIntegral.integral_const_mul] at hh
      exact hh.trans (by have hm := mul_le_mul_of_nonneg_left hF6a (show 0 ≤ 2*A by positivity); nlinarith only [hm])
    · have hm := mul_le_mul_of_nonneg_right (hF1 t ht) (Real.exp_pos (b t)).le
      have he : Real.exp (-b t)*Real.exp (b t) = 1 := by rw [← Real.exp_add]; simp
      calc
        gamma t = (Real.exp (-b t)*gamma t)*Real.exp (b t) := by rw [mul_right_comm,he,one_mul]
        _ ≤ _ := hm

end CriticalCollapse.BpChainB
