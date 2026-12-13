module

public import CriticalCollapse.Proofs.GAb1.Formula
public import CriticalCollapse.Proofs.GAb1.Holder

@[expose] public section

namespace CriticalCollapse.GAb1

open Real Set MeasureTheory intervalIntegral Filter Topology YClass
  Abel Abel2 Centre Flat Ab3H Ab3Full

/-- The sum C¹ norm explicitly required by:
‖f‖₀+‖f′‖₀. The landed ckNorm uses a maximum, so this source convention
has a separate unfrozen carrier. All derivatives are within [0,ℓ]. -/
noncomputable def sourceC1Norm (ℓ : ℝ) (f : ℝ → ℝ) : ℝ :=
  supNorm ℓ f + supNorm ℓ (derivWithin f (Icc 0 ℓ))

/-- The Y¹ norm with the source sum convention, and L.137. -/
noncomputable def sourceY1Norm (α ℓ : ℝ) (f : ℝ → ℝ) : ℝ :=
  sourceC1Norm ℓ f + y1Semi α ℓ f

/-- The C¹,β norm with the source sum convention,. -/
noncomputable def sourceC1HolderNorm (β ℓ : ℝ) (f : ℝ → ℝ) : ℝ :=
  sourceC1Norm ℓ f + holderSemi β ℓ (derivWithin f (Icc 0 ℓ))

/-- Graph node CTX-AB1: all three exact source
constants are nonnegative (and C_A1 is positive). -/
lemma ctxAb1_constants_nonneg {α : ℝ} (hα : 1/2 < α ∧ α < 1) :
    0 ≤ ctxAb1Ca α ∧ 0 ≤ ctxAb1CM α ∧ 0 < ctxAb1CA α := by
  have hc1 : 0 ≤ yc1 α := yc1_nonneg hα.1
  have hc2 : 0 ≤ yc2 α := zero_le_one.trans one_le_yc2
  have hβ : 0 < α-1/2 := by linarith [hα.1]
  have hCa : 0 ≤ ctxAb1Ca α := by unfold ctxAb1Ca; positivity
  have hCM : 0 ≤ ctxAb1CM α := by unfold ctxAb1CM; positivity
  exact ⟨hCa, hCM, by unfold ctxAb1CA; linarith⟩

/-- Graph node CTX-AB1: the exact source Hölder
seminorm bound for the actual within derivative of the inverse. -/
theorem ctxAb1_derivative_holder {α ℓ : ℝ} (hα : 1/2 < α ∧ α < 1)
    (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) {f : ℝ → ℝ} (hf : MemY1 α ℓ f) :
    BddAbove (holderSet (α-1/2) ℓ (derivWithin (abelInverse ℓ f) (Icc 0 ℓ))) ∧
      holderSemi (α-1/2) ℓ (derivWithin (abelInverse ℓ f) (Icc 0 ℓ)) ≤
        ctxAb1CM α*y1Semi α ℓ f := by
  have hde := (ctxAb1_C1 hα hℓ hℓ1 hf).2.2.1
  apply holder_semi_le
  · exact mul_nonneg (ctxAb1_constants_nonneg hα).2.1 wSemi_nonneg
  · intro x hx y hy
    rw [hde x hx, hde y hy]
    exact ctxAb1_M1_holder hα hℓ hℓ1 hf hx hy

/-- Graph node CTX-AB1: the full source
sum-norm estimate with exactly C_A1=4+C_a1+C_M1. -/
theorem ctxAb1_norm_bound {α ℓ : ℝ} (hα : 1/2 < α ∧ α < 1)
    (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) {f : ℝ → ℝ} (hf : MemY1 α ℓ f) :
    sourceC1HolderNorm (α-1/2) ℓ (abelInverse ℓ f) ≤ ctxAb1CA α*sourceY1Norm α ℓ f := by
  let q := derivWithin f (Icc 0 ℓ)
  let F := abelInverse ℓ f
  let N0 := supNorm ℓ f
  let N1 := supNorm ℓ q
  let S := y1Semi α ℓ f
  have hN0 : 0 ≤ N0 := supNorm_nonneg
  have hN1 : 0 ≤ N1 := supNorm_nonneg
  have hS : 0 ≤ S := wSemi_nonneg
  have hCa := (ctxAb1_constants_nonneg hα).1
  have hCM := (ctxAb1_constants_nonneg hα).2.1
  have hβ : 0 < α-1/2 := by linarith [hα.1]
  have hF := ctxAb1_C1 hα hℓ hℓ1 hf
  have h0 : (0 : ℝ) ∈ Icc 0 ℓ := ⟨le_rfl, hℓ.le⟩
  have hf0 : |f 0| ≤ N0 := by simpa using abs_le_supNorm (j := 0) hf.1 (by norm_num) h0
  have hq : ∀ t ∈ Icc 0 ℓ, |q t| ≤ N1 := by
    intro t ht
    simpa only [iteratedDerivWithin_one] using abs_le_supNorm (j := 1) hf.1 le_rfl ht
  have hFpt : ∀ τ ∈ Icc 0 ℓ, |F τ| ≤ N0+2*N1 := by
    intro τ hτ
    have hint := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) zero_le_one
      (f := fun x => q (τ*x)*(1-x) ^ (-(1/2 : ℝ)))
      (g := fun x => N1*(1-x) ^ (-(1/2 : ℝ)))
      (Eventually.of_forall fun x hx => by
        have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
        have hk0 := Real.rpow_nonneg (by linarith [hx.2] : 0 ≤ 1-x) (-(1/2 : ℝ))
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hk0]
        exact mul_le_mul_of_nonneg_right (hq _ (mul_mem hτ hxI)) hk0)
      (intervalIntegrable_one_sub_rpow.const_mul _)
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul, integral_kernel_eq_two] at hint
    have ht : |τ| ≤ 1 := by rw [abs_of_nonneg hτ.1]; exact hτ.2.trans hℓ1
    have hprod := mul_le_mul ht hint (abs_nonneg _) zero_le_one
    have htri := abs_add_le (f 0)
      (τ*∫ x in (0 : ℝ)..1, q (τ*x)*(1-x) ^ (-(1/2 : ℝ)))
    rw [abs_mul] at htri
    change |f 0+τ*(∫ x in (0 : ℝ)..1, q (τ*x)*(1-x) ^ (-(1/2 : ℝ)))| ≤ _
    linarith
  have hFdpt : ∀ τ ∈ Icc 0 ℓ, |derivWithin F (Icc 0 ℓ) τ| ≤ 2*N1+ctxAb1Ca α*S := by
    intro τ hτ
    have hv := ctxAb1_M1_vertex hα hℓ hf hτ
    rw [← hF.2.2.1 τ hτ] at hv
    have hp : τ ^ (α-1/2) ≤ 1 := Real.rpow_le_one hτ.1 (hτ.2.trans hℓ1) hβ.le
    have hb := mul_le_mul_of_nonneg_left hp (mul_nonneg hCa hS)
    have ht := abs_sub_abs_le_abs_sub (derivWithin F (Icc 0 ℓ) τ) (2*q 0)
    have hq0 := hq 0 h0
    rw [abs_mul, abs_two] at ht
    change |derivWithin F (Icc 0 ℓ) τ-2*q 0| ≤ ctxAb1Ca α*S*τ ^ (α-1/2) at hv
    nlinarith
  have hFs : supNorm ℓ F ≤ N0+2*N1 := by
    apply Real.sSup_le _ (by positivity)
    rintro z ⟨τ, hτ, rfl⟩
    exact hFpt τ hτ
  have hFds : supNorm ℓ (derivWithin F (Icc 0 ℓ)) ≤ 2*N1+ctxAb1Ca α*S := by
    apply Real.sSup_le _ (by positivity)
    rintro z ⟨τ, hτ, rfl⟩
    exact hFdpt τ hτ
  have hHs := (ctxAb1_derivative_holder hα hℓ hℓ1 hf).2
  unfold sourceC1HolderNorm sourceC1Norm sourceY1Norm ctxAb1CA
  change supNorm ℓ F+supNorm ℓ (derivWithin F (Icc 0 ℓ))+
    holderSemi (α-1/2) ℓ (derivWithin F (Icc 0 ℓ)) ≤
    (4+ctxAb1Ca α+ctxAb1CM α)*(N0+N1+S)
  nlinarith [mul_nonneg hCa hN0, mul_nonneg hCa hN1,
    mul_nonneg hCM hN0, mul_nonneg hCM hN1]

/-- Graph node CTX-AB1: the complete weighted
one-order-down Abel inversion theorem, with all four source clauses and their
exact constants, uniformly over 0<ℓ≤1. The norm is the source's sum norm. -/
theorem ctxAb1 {α ℓ : ℝ} (hα : 1/2 < α ∧ α < 1) (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1)
    {f : ℝ → ℝ} (hf : MemY1 α ℓ f) :
    MemC1Holder (α-1/2) ℓ (abelInverse ℓ f) ∧
    (∀ τ ∈ Icc 0 ℓ, HasDerivWithinAt (abelInverse ℓ f)
      (abelM1 (derivWithin f (Icc 0 ℓ)) τ) (Icc 0 ℓ) τ) ∧
    (∀ τ ∈ Icc 0 ℓ, derivWithin (abelInverse ℓ f) (Icc 0 ℓ) τ =
      abelM1 (derivWithin f (Icc 0 ℓ)) τ) ∧
    abelInverse ℓ f 0 = f 0 ∧
    derivWithin (abelInverse ℓ f) (Icc 0 ℓ) 0 = 2*derivWithin f (Icc 0 ℓ) 0 ∧
    (∀ τ ∈ Icc 0 ℓ, |derivWithin (abelInverse ℓ f) (Icc 0 ℓ) τ -
        2*derivWithin f (Icc 0 ℓ) 0| ≤ ctxAb1Ca α*y1Semi α ℓ f*τ ^ (α-1/2)) ∧
    holderSemi (α-1/2) ℓ (derivWithin (abelInverse ℓ f) (Icc 0 ℓ)) ≤
      ctxAb1CM α*y1Semi α ℓ f ∧
    sourceC1HolderNorm (α-1/2) ℓ (abelInverse ℓ f) ≤ ctxAb1CA α*sourceY1Norm α ℓ f := by
  have hC := ctxAb1_C1 hα hℓ hℓ1 hf
  have hH := ctxAb1_derivative_holder hα hℓ hℓ1 hf
  refine ⟨⟨hC.1, hH.1⟩, hC.2.1, hC.2.2.1, gtCtAb3_value_zero ℓ f, hC.2.2.2,
    ?_, hH.2, ctxAb1_norm_bound hα hℓ hℓ1 hf⟩
  intro τ hτ
  rw [hC.2.2.1 τ hτ]
  exact ctxAb1_M1_vertex hα hℓ hf hτ

end CriticalCollapse.GAb1
