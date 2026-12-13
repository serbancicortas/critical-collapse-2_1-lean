module

public import CriticalCollapse.Proofs.RrChainC.StripMixedIntegrals
public import CriticalCollapse.Proofs.RrChainC.StripRectangleIntegrals

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set MeasureTheory

/-- Graph node STRIP2-B (STRIP2-CLOSE §2.7(e3)): integrate the
incoming A2 slices on the closed rectangle. Convergence and the change
of integration order follow from continuity, not extra hypotheses. -/
theorem strip2B_integratedSliceEnergy {u uEnd VEnd V a M : ℝ}
    (hu : u ≤ uEnd) (huEnd : uEnd < 0) (hV : VEnd ≤ V)
    {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (Icc u uEnd ×ˢ Icc VEnd V))
    (henergy : ∀ t ∈ Icc VEnd V,
      (∫ s in u..uEnd, |s|^a*f (s,t)^2) ≤ M) :
    (∫ s in u..uEnd, ∫ t in VEnd..V, |s|^a*f (s,t)^2) ≤ (V-VEnd)*M := by
  have hc : ContinuousOn (fun q : ℝ × ℝ => |q.1|^a*f q^2)
      (Icc u uEnd ×ˢ Icc VEnd V) :=
    (continuous_fst.abs.continuousOn.rpow_const
      (fun q hq => Or.inl (abs_pos.mpr (hq.1.2.trans_lt huEnd).ne).ne')).mul (hf.pow 2)
  rw [strip2B_rectangleSwap hu hV hc]
  have hi := (strip2B_outerIntervalIntegrable hu hV hc).2
  have hh := intervalIntegral.integral_mono_on (μ := volume) hV hi
    (intervalIntegrable_const (c := M)) henergy
  simpa only [intervalIntegral.integral_const, smul_eq_mul] using hh

/-- Graph node STRIP2-B (STRIP2-CLOSE §2.7(e3)): the complete
error-error scalar product is controlled by A2 and the H1 dissipation,
with the corrected current-point power 1-a. No pointwise error bound
or square-integrability premise is assumed. -/
theorem strip2B_errorProduct {u uEnd VEnd V a A D : ℝ}
    (hu : u ≤ uEnd) (huEnd : uEnd < 0) (hV : VEnd ≤ V) (ha : a ≤ 1)
    {f g : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (Icc u uEnd ×ˢ Icc VEnd V))
    (hg : ContinuousOn g (Icc u uEnd ×ˢ Icc VEnd V))
    (hA : ∀ t ∈ Icc VEnd V, (∫ s in u..uEnd, |s|^a*f (s,t)^2) ≤ A)
    (hD : (∫ s in u..uEnd, ∫ t in VEnd..V, |s|^(-1 : ℝ)*g (s,t)^2) ≤ D) :
    (∫ s in u..uEnd, ∫ t in VEnd..V, |f (s,t)| *|g (s,t)|) ≤
      Real.sqrt ((V-VEnd)*A) * Real.sqrt (|u|^(1-a)*D) := by
  have hfirst := strip2B_integratedSliceEnergy hu huEnd hV hf hA
  have hsecond : (∫ s in u..uEnd, ∫ t in VEnd..V, |s|^(-a)*g (s,t)^2) ≤
      |u|^(1-a)*D := by
    have hh := strip2B_weightedIntegralComparison (p := (-1 : ℝ))
      hu huEnd hV (show 0 ≤ 1-a by linarith) hg
    have he : (-1 : ℝ)+(1-a) = -a := by ring
    rw [he] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hD (by positivity))
  exact (strip2B_weightedMixedIntegral (a := a) hu huEnd hV hf hg).trans
    (mul_le_mul (Real.sqrt_le_sqrt hfirst) (Real.sqrt_le_sqrt hsecond)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

end CriticalCollapse.RrChainC
