module

public import Mathlib

@[expose] public section

namespace CriticalCollapse.Prio12

open Set MeasureTheory

/-- RR64B-CLOSE §3.1. Compress the unused right tail of a trace into a
short interval while preserving the trace and its derivatives on the
closed matching interval. The compression has derivative in [0,1]. -/
theorem rr64b1_traceCompression {b e : ℝ} (hbe : b < e) :
    ∃ s : ℝ → ℝ, ContDiff ℝ 2 s ∧ EqOn s id (Iic b) ∧
      (∀ x, s x ≤ x) ∧ (∀ x, b ≤ x → s x ∈ Icc b e) ∧
      ∀ x, 0 ≤ deriv s x ∧ deriv s x ≤ 1 := by
  let q := fun x : ℝ => 1 - Real.smoothTransition ((x - b) / (e - b))
  let s := fun x : ℝ => b + ∫ t in b..x, q t
  have hq : ContDiff ℝ 1 q :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const _))
  have hq0 (x : ℝ) : 0 ≤ q x := sub_nonneg.mpr (Real.smoothTransition.le_one _)
  have hq1 (x : ℝ) : q x ≤ 1 := sub_le_self _ (Real.smoothTransition.nonneg _)
  have hleft (x : ℝ) (hx : x ≤ b) : q x = 1 := by
    dsimp [q]
    rw [Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_pos.mpr hbe).le), sub_zero]
  have hright (x : ℝ) (hx : e ≤ x) : q x = 0 := by
    dsimp [q]
    rw [Real.smoothTransition.one_of_one_le
      ((le_div_iff₀ (sub_pos.mpr hbe)).mpr (by linarith)), sub_self]
  have hder (x : ℝ) : HasDerivAt s (q x) x :=
    (intervalIntegral.integral_hasDerivAt_right (hq.continuous.intervalIntegrable _ _)
      hq.continuous.stronglyMeasurable.stronglyMeasurableAtFilter hq.continuous.continuousAt).const_add _
  have hderEq : deriv s = q := funext fun x => (hder x).deriv
  have hs : ContDiff ℝ 2 s := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
    exact ⟨fun x => (hder x).differentiableAt, by simp, hderEq ▸ hq⟩
  have hsid : EqOn s id (Iic b) := by
    intro x hx
    change x ≤ b at hx
    have hInt : (∫ t in b..x, q t) = ∫ _ in b..x, (1 : ℝ) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_comm, uIcc_of_le hx]
      exact fun y hy => hleft y hy.2
    simp only [s, id_eq, hInt, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    ring
  have hIntegral (x : ℝ) (hx : b ≤ x) : 0 ≤ ∫ t in b..x, q t :=
    intervalIntegral.integral_nonneg hx (fun t _ => hq0 t)
  have hSize (x : ℝ) (hx : b ≤ x) : s x ≤ x := by
    have hh := intervalIntegral.integral_mono_on (μ := volume) hx
      (hq.continuous.intervalIntegrable b x) (continuous_const.intervalIntegrable b x)
      (fun t _ => hq1 t)
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hh
    dsimp only [s]
    linarith
  refine ⟨s, hs, hsid, ?_, ?_, ?_⟩
  · intro x
    rcases le_total x b with hx | hx
    · exact (hsid hx).le
    · exact hSize x hx
  · intro x hx
    refine ⟨le_add_of_nonneg_right (hIntegral x hx), ?_⟩
    rcases le_total x e with hxe | hex
    · exact (hSize x hx).trans hxe
    have hZero : (∫ t in e..x, q t) = 0 := by
      calc
        _ = ∫ _ in e..x, (0 : ℝ) :=
          intervalIntegral.integral_congr (uIcc_of_le hex ▸ fun t ht => hright t ht.1)
        _ = 0 := by simp
    have hSplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hq.continuous.intervalIntegrable b e) (hq.continuous.intervalIntegrable e x)
    rw [hZero, add_zero] at hSplit
    exact (congrArg (b + ·) hSplit.symm).le.trans (hSize e hbe.le)
  · intro x
    rw [hderEq]
    exact ⟨hq0 x, hq1 x⟩

end CriticalCollapse.Prio12
