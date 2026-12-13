module

public import CriticalCollapse.Proofs.BpChainB.TermIAnalysis

@[expose] public section
namespace CriticalCollapse.BpChainB
open Set MeasureTheory

/-- BP-PERT-b#terms,: integrate a
constant majorant over the negative incoming source interval, whose length
is at most U=|u0|. -/
theorem incoming_constant_majorant {u0 u C : ℝ} {f : ℝ → ℝ}
    (hu : u ∈ Ico u0 0) (hC : 0 ≤ C) (hf : ContinuousOn f (Icc u0 u))
    (hbound : ∀ t ∈ Icc u0 u, f t ≤ C) :
    (∫ t in u0..u, f t) ≤ |u0| *C := by
  have hi := intervalIntegral.integral_mono_on hu.1
    (hf.intervalIntegrable_of_Icc (μ := volume) hu.1)
    (continuousOn_const.intervalIntegrable_of_Icc (μ := volume) hu.1) hbound
  rw [intervalIntegral.integral_const,smul_eq_mul] at hi
  have hlen : u-u0 ≤ |u0| := by
    rw [abs_of_neg (hu.1.trans_lt hu.2)]
    linarith only [hu.2]
  exact hi.trans (mul_le_mul_of_nonneg_right hlen hC)

/-- BP-PERT-b#terms,: integrate an
actual source density using the exact F4 primitive, keeping all constants. -/
theorem incoming_F4_majorant {u0 u L s C : ℝ} {f gamma : ℝ → ℝ}
    (hu : u0 ≤ u) (hf : ContinuousOn f (Icc u0 u))
    (hg : ContinuousOn gamma (Icc u0 u))
    (hbound : ∀ t ∈ Icc u0 u, f t ≤ C*(t^2*gamma t))
    (hF4 : (∫ t in u0..u, t^2*gamma t) = (16/L)*s) :
    (∫ t in u0..u, f t) ≤ C*(16/L)*s := by
  have hc : ContinuousOn (fun t => C*(t^2*gamma t)) (Icc u0 u) :=
    ((continuousOn_id.pow 2).mul hg).const_mul C
  have hi := intervalIntegral.integral_mono_on hu
    (hf.intervalIntegrable_of_Icc (μ := volume) hu)
    (hc.intervalIntegrable_of_Icc (μ := volume) hu) hbound
  rw [intervalIntegral.integral_const_mul,hF4] at hi
  simpa only [mul_assoc] using hi

end CriticalCollapse.BpChainB
