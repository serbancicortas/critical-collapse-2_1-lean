module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.ExtOwnerB
open Set MeasureTheory

/-- Graph node P5IMP-DA2, analytic step (P51-P52-IMPROVE section 4.3):
a continuous rectangular source has an integrable iterated integral,
including degenerate rectangles. -/
theorem rectangle_outer_integrable {a b c d : ℝ} {f : ℝ × ℝ → ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hf : ContinuousOn f (Icc a b ×ˢ Icc c d)) :
    IntervalIntegrable (fun s => ∫ t in c..d, f (s,t)) volume a b := by
  have hi : IntegrableOn f (Icc a b ×ˢ Icc c d) :=
    hf.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hip : Integrable f ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))) := by
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
    exact hi
  have ho := hip.integral_prod_left
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  change Integrable (fun s => ∫ t in c..d, f (s,t)) (volume.restrict (Icc a b))
  simpa only [intervalIntegral.integral_of_le hcd,← integral_Icc_eq_integral_Ioc] using ho

/-- Graph node P5IMP-DA2, analytic step (P51-P52-IMPROVE section 4.3):
Fubini for continuous scalar sources on the closed source rectangle. -/
theorem rectangle_integral_swap {a b c d : ℝ} {f : ℝ × ℝ → ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hf : ContinuousOn f (Icc a b ×ˢ Icc c d)) :
    (∫ s in a..b, ∫ t in c..d, f (s,t)) = ∫ t in c..d, ∫ s in a..b, f (s,t) := by
  apply intervalIntegral_intervalIntegral_swap
  have hi : IntegrableOn f (Icc a b ×ˢ Icc c d) :=
    hf.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  apply hi.mono_set
  rw [uIoc_of_le hab,uIoc_of_le hcd]
  exact prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self

/-- Graph node P5IMP-DA2, analytic step (P51-P52-IMPROVE section 4.3):
the absolute double integral is controlled by any continuous bound for
the inner absolute integral. -/
theorem rectangle_integral_bound {a b c d : ℝ} {f : ℝ × ℝ → ℝ} {g : ℝ → ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hf : ContinuousOn f (Icc a b ×ˢ Icc c d))
    (hg : ContinuousOn g (Icc a b))
    (hbound : ∀ s ∈ Icc a b, (∫ t in c..d, |f (s,t)|) ≤ g s) :
    |∫ s in a..b, ∫ t in c..d, f (s,t)| ≤ ∫ s in a..b, g s := by
  apply (show |∫ s in a..b, ∫ t in c..d, f (s,t)| ≤
      ∫ s in a..b, |∫ t in c..d, f (s,t)| from by
    simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
      (f := fun s => ∫ t in c..d, f (s,t)) (μ := volume) hab).trans
  apply intervalIntegral.integral_mono_on hab
    (rectangle_outer_integrable hab hcd hf).abs (hg.intervalIntegrable_of_Icc hab)
  intro s hs
  exact (show |∫ t in c..d, f (s,t)| ≤ ∫ t in c..d, |f (s,t)| from by
    simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
      (f := fun t => f (s,t)) (μ := volume) hcd).trans (hbound s hs)

end CriticalCollapse.ExtOwnerB
