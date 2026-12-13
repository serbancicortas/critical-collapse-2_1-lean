module

public import CriticalCollapse.Proofs.W3V3.QuotientEstimates

@[expose] public section

namespace CriticalCollapse.W3V3

open Set MeasureTheory intervalIntegral Filter Topology

/-- Graph node MG-W3V#dv3phi/route-difference-quotients:
the residual error equation implies the source integral inequality and exponential bound. -/
theorem residualEquation_bound {E A R : ℝ → ℝ} {U M e₀ e₁ c : ℝ}
    (hE : ContinuousOn E (Icc 0 U)) (hA : ContinuousOn A (Icc 0 U))
    (hR : ContinuousOn R (Icc 0 U)) (hM : 0 ≤ M) (he₀ : 0 ≤ e₀) (he₁ : 0 ≤ e₁)
    (hc : |c| ≤ e₀) (hAb : ∀ s ∈ Icc 0 U, |A s| ≤ M)
    (hRb : ∀ s ∈ Icc 0 U, |R s| ≤ e₁)
    (heq : ∀ u ∈ Icc 0 U, E u = c + ∫ s in 0..u, (A s * E s + R s)) :
    (∀ u ∈ Icc 0 U, |E u| ≤ e₀ + U * e₁ + M * ∫ s in 0..u, |E s|) ∧
    ∀ u ∈ Icc 0 U, |E u| ≤ (e₀ + U * e₁) * Real.exp (M * U) := by
  have hi : ∀ u ∈ Icc 0 U,
      |E u| ≤ e₀ + U * e₁ + M * ∫ s in 0..u, |E s| := by
    intro u hu
    have hsub : Icc 0 u ⊆ Icc 0 U := Icc_subset_Icc_right hu.2
    have hF : ContinuousOn (fun s => A s * E s + R s) (Icc 0 u) :=
      ((hA.mul hE).add hR).mono hsub
    have hG : ContinuousOn (fun s => M * |E s| + e₁) (Icc 0 u) :=
      ((hE.abs.const_mul M).add continuousOn_const).mono hsub
    have hb : ∀ s ∈ Icc 0 u, |A s * E s + R s| ≤ M * |E s| + e₁ := by
      intro s hs
      calc
        |A s * E s + R s| ≤ |A s * E s| + |R s| := abs_add_le _ _
        _ ≤ M * |E s| + e₁ := by
          rw [abs_mul]
          exact add_le_add (mul_le_mul_of_nonneg_right (hAb s (hsub hs)) (abs_nonneg _))
            (hRb s (hsub hs))
    have hmono := integral_mono_on (μ := volume) hu.1
      (hF.abs.intervalIntegrable_of_Icc hu.1) (hG.intervalIntegrable_of_Icc hu.1) hb
    have hint : |∫ s in 0..u, (A s * E s + R s)| ≤
        M * (∫ s in 0..u, |E s|) + u * e₁ := by
      calc
        _ ≤ ∫ s in 0..u, |A s * E s + R s| := abs_integral_le_integral_abs hu.1
        _ ≤ ∫ s in 0..u, (M * |E s| + e₁) := hmono
        _ = _ := by
          rw [integral_add ((hE.abs.const_mul M).mono hsub |>.intervalIntegrable_of_Icc hu.1)
            (intervalIntegrable_const), intervalIntegral.integral_const_mul]
          simp
    rw [heq u hu]
    have hmul := mul_le_mul_of_nonneg_right hu.2 he₁
    calc
      _ ≤ |c| + |∫ s in 0..u, (A s * E s + R s)| := abs_add_le _ _
      _ ≤ e₀ + (M * (∫ s in 0..u, |E s|) + u * e₁) := add_le_add hc hint
      _ ≤ _ := by linarith
  refine ⟨hi, ?_⟩
  intro u hu
  have hb := differenceQuotient_error_bound hE hM hi u hu
  have hexp : Real.exp (M * u) ≤ Real.exp (M * U) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu.2 hM)
  have he : 0 ≤ e₀ + U * e₁ := by
    have hU : 0 ≤ U := hu.1.trans hu.2
    positivity
  exact hb.trans (mul_le_mul_of_nonneg_left hexp he)

/-- Graph node EXT:linear-volterra-param:
uniqueness of continuous scalar Volterra solutions on a closed time interval. -/
theorem linearVolterra_uniqueness_on {U y₀ : ℝ} {A g W V : ℝ → ℝ}
    (hA : ContinuousOn A (Icc 0 U)) (hg : ContinuousOn g (Icc 0 U))
    (hW : ContinuousOn W (Icc 0 U)) (hV : ContinuousOn V (Icc 0 U))
    (hWeq : ∀ u ∈ Icc 0 U, W u = y₀ + ∫ s in 0..u, (A s * W s + g s))
    (hVeq : ∀ u ∈ Icc 0 U, V u = y₀ + ∫ s in 0..u, (A s * V s + g s)) :
    EqOn W V (Icc 0 U) := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  let M := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hAb : ∀ s ∈ Icc 0 U, |A s| ≤ M := by
    intro s hs
    have hb : |A s| ≤ M₀ := by simpa [Real.norm_eq_abs] using hM₀ s hs
    exact hb.trans (le_max_left _ _)
  have heq : ∀ u ∈ Icc 0 U, W u - V u = 0 + ∫ s in 0..u,
      (A s * (W s - V s) + 0) := by
    intro u hu
    have hsub : Icc 0 u ⊆ Icc 0 U := Icc_subset_Icc_right hu.2
    have hWi : IntervalIntegrable (fun s => A s * W s + g s) volume 0 u :=
      ((hA.mul hW).add hg).mono hsub |>.intervalIntegrable_of_Icc hu.1
    have hVi : IntervalIntegrable (fun s => A s * V s + g s) volume 0 u :=
      ((hA.mul hV).add hg).mono hsub |>.intervalIntegrable_of_Icc hu.1
    have hInt : (∫ s in 0..u, (A s * W s + g s)) -
        (∫ s in 0..u, (A s * V s + g s)) =
        ∫ s in 0..u, (A s * (W s - V s) + 0) := by
      rw [← integral_sub hWi hVi]
      apply integral_congr
      intro s _
      ring
    rw [hWeq u hu, hVeq u hu]
    linarith
  have hb := residualEquation_bound (hW.sub hV) hA continuousOn_const hM
    (e₀ := 0) (e₁ := 0) (c := 0) le_rfl le_rfl (by simp) hAb (by simp) heq
  intro u hu
  have hz : |W u - V u| ≤ 0 := by simpa using hb.2 u hu
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hz)

/-- Graph node MG-W3V#dv3phi/route-difference-quotients: subtracting two linear Volterra equations yields the exact residual
identity; no error estimate is assumed. -/
theorem volterraDifference_equation {U x₀ y₀ : ℝ} {x y A a b g : ℝ → ℝ}
    (hx : ContinuousOn x (Icc 0 U)) (hy : ContinuousOn y (Icc 0 U))
    (hA : ContinuousOn A (Icc 0 U)) (ha : ContinuousOn a (Icc 0 U))
    (hb : ContinuousOn b (Icc 0 U)) (hg : ContinuousOn g (Icc 0 U))
    (heqx : ∀ u ∈ Icc 0 U, x u = x₀ + ∫ s in 0..u, (A s * x s + b s))
    (heqy : ∀ u ∈ Icc 0 U, y u = y₀ + ∫ s in 0..u, (a s * y s + g s)) :
    ∀ u ∈ Icc 0 U, x u - y u = (x₀-y₀) + ∫ s in 0..u,
      (A s * (x s-y s) + ((A s-a s)*y s+b s-g s)) := by
  intro u hu
  have hsub : Icc 0 u ⊆ Icc 0 U := Icc_subset_Icc_right hu.2
  have hxi : IntervalIntegrable (fun s => A s*x s+b s) volume 0 u :=
    ((hA.mul hx).add hb).mono hsub |>.intervalIntegrable_of_Icc hu.1
  have hyi : IntervalIntegrable (fun s => a s*y s+g s) volume 0 u :=
    ((ha.mul hy).add hg).mono hsub |>.intervalIntegrable_of_Icc hu.1
  have hi : (∫ s in 0..u, (A s*x s+b s)) - (∫ s in 0..u, (a s*y s+g s)) =
      ∫ s in 0..u, (A s*(x s-y s)+((A s-a s)*y s+b s-g s)) := by
    rw [← integral_sub hxi hyi]
    apply integral_congr
    intro s _
    ring
  rw [heqx u hu, heqy u hu]
  linarith

end CriticalCollapse.W3V3
