module

public import CriticalCollapse.Proofs.Gt18L2.AbelLower

@[expose] public section

namespace CriticalCollapse.C3Ab3Full

open Set YClass Abel Centre C3Formula LegendreK Ab3H Gt18L2

/-- Graph node C3-AB3 ( B-3):
the complete C³ estimate, also for the degenerate closed-interval carriers. -/
theorem c3Ab3_norm {α ℓ : ℝ} (hα : 1 / 2 < α ∧ α < 1) (hℓ1 : ℓ ≤ 1)
    {f : ℝ → ℝ} (hf : MemY3 α ℓ f) :
    ckNorm 3 ℓ (abelInverse ℓ f) ≤
      4 * ckNorm 3 ℓ f + c3Ab3Ca α * y3Semi α ℓ f := by
  by_cases hℓ : 0 < ℓ
  · exact c3Ab3_lower_C3 hα hℓ hℓ1 hf
  have hℓ0 : ℓ ≤ 0 := le_of_not_gt hℓ
  have hn : 0 ≤ ckNorm 3 ℓ f := ckNorm_nonneg
  have hb : ckNorm 3 ℓ (abelInverse ℓ f) ≤ ckNorm 3 ℓ f := by
    apply ckNorm_le hn
    intro j hj x hx
    have hx0 : x = 0 := by linarith [hx.1, hx.2]
    have he : ℓ = 0 := by linarith [hx.1, hx.2]
    subst x
    subst ℓ
    cases j with
    | zero =>
        simpa only [iteratedDerivWithin_zero, abelInverse, zero_mul, add_zero] using
          abs_le_ckNorm (j := 0) hf.1 (by norm_num) hx
    | succ j =>
        rw [iteratedDerivWithin_succ, derivWithin_Icc_self_zero]
        simpa only [abs_zero] using hn
  have hs : y3Semi α ℓ f = 0 := wSemi_eq_zero hℓ0
  rw [hs, mul_zero, add_zero]
  linarith

/-- Graph node C3-AB3: Abel inversion sends
Y³ data to C³ with beta-Hölder third derivative. This assembles the exact
Marchaud formula, vertex value, prescribed vertex and Hölder constants, and
the complete C³ bound. The constants are the landed functions of alpha alone. -/
theorem c3Ab3 {α ℓ : ℝ} (hα : 1 / 2 < α ∧ α < 1) (hℓ1 : ℓ ≤ 1)
    {f : ℝ → ℝ} (hf : MemY3 α ℓ f) :
    ContDiffOn ℝ 3 (abelInverse ℓ f) (Icc 0 ℓ) ∧
    (∀ τ ∈ Ioc 0 ℓ,
      iteratedDerivWithin 3 (abelInverse ℓ f) (Icc 0 ℓ) τ =
        abelM3 (iteratedDerivWithin 3 f (Icc 0 ℓ)) τ) ∧
    abelM3 (iteratedDerivWithin 3 f (Icc 0 ℓ)) 0 =
      (16 / 5) * iteratedDerivWithin 3 f (Icc 0 ℓ) 0 ∧
    (0 < ℓ → iteratedDerivWithin 3 (abelInverse ℓ f) (Icc 0 ℓ) 0 =
      (16 / 5) * iteratedDerivWithin 3 f (Icc 0 ℓ) 0) ∧
    (∀ τ ∈ Ioc 0 ℓ,
      |iteratedDerivWithin 3 (abelInverse ℓ f) (Icc 0 ℓ) τ -
        (16 / 5) * iteratedDerivWithin 3 f (Icc 0 ℓ) 0| ≤
          c3Ab3Ca α * y3Semi α ℓ f * τ ^ (α - 1 / 2)) ∧
    BddAbove (holderSet (α - 1 / 2) ℓ
      (iteratedDerivWithin 3 (abelInverse ℓ f) (Icc 0 ℓ))) ∧
    holderSemi (α - 1 / 2) ℓ
      (iteratedDerivWithin 3 (abelInverse ℓ f) (Icc 0 ℓ)) ≤
        c3Ab3CM α * y3Semi α ℓ f ∧
    ckNorm 3 ℓ (abelInverse ℓ f) ≤
      4 * ckNorm 3 ℓ f + c3Ab3Ca α * y3Semi α ℓ f := by
  obtain ⟨hv, -, h0, hC⟩ := c3Ab3_vertexBound hα hℓ1 hf
  obtain ⟨hB, hH⟩ := c3Ab3_holderBound hα hℓ1 hf
  exact ⟨hC, fun τ hτ => ((c3Ab3_formula hα hℓ1 hf).1 τ hτ).2.2.2,
    abelM3_zero _, h0, hv, hB, hH, c3Ab3_norm hα hℓ1 hf⟩

/-- Graph node C3-AB3: the explicit C³,beta norm estimate
with C_A³ fixed independently of the interval and datum. -/
theorem c3Ab3_holderNorm {α ℓ : ℝ} (hα : 1 / 2 < α ∧ α < 1) (hℓ1 : ℓ ≤ 1)
    {f : ℝ → ℝ} (hf : MemY3 α ℓ f) :
    c3HolderNorm (α - 1 / 2) ℓ (abelInverse ℓ f) ≤ c3Ab3CA α * y3Norm α ℓ f := by
  by_cases hℓ : 0 < ℓ
  · exact c3Ab3_lower_holder hα hℓ hℓ1 hf
  have hn := c3Ab3_norm hα hℓ1 hf
  have hh := (c3Ab3_holderBound hα hℓ1 hf).2
  have hS : y3Semi α ℓ f = 0 := wSemi_eq_zero (le_of_not_gt hℓ)
  have hCA : 4 ≤ c3Ab3CA α := by
    have hc1 := yc1_nonneg hα.1
    have hc2 : 0 ≤ yc2 α := zero_le_one.trans one_le_yc2
    have hb : 0 < α - 1 / 2 := by linarith [hα.1]
    have hm := c3Ab3CM_nonneg hα
    have ha : 0 ≤ Flat.gtCtAb2Ca α := by unfold Flat.gtCtAb2Ca; positivity
    have ha3 : 0 ≤ c3Ab3Ca α := by unfold c3Ab3Ca; positivity
    unfold c3Ab3CA
    linarith
  unfold c3HolderNorm y3Norm
  rw [hS] at hn hh ⊢
  nlinarith [ckNorm_nonneg (k := 3) (ℓ := ℓ) (f := f)]

end CriticalCollapse.C3Ab3Full
