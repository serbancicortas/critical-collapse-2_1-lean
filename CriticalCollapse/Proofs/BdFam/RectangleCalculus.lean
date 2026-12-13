module

public import CriticalCollapse.Proofs.BdFam.SourceRegularity
public import Mathlib.Topology.Order.Compact

@[expose] public section

namespace CriticalCollapse.BdFam.Source

open Set MeasureTheory intervalIntegral

/-- Graph node BD-R, calculus for BDFAM-CLOSE section 2.1(ii):
closed-chart C1 regularity supplies the frozen partialU on a horizontal slice. -/
theorem chart_slice_U_REG {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {v a b : ℝ}
    (hab : a ≤ b) (hD : UniqueDiffOn ℝ D)
    (hDomain : ∀ x ∈ Icc a b, (x, v) ∈ D)
    (hf : ContDiffOn ℝ 1 f D) :
    ContinuousOn (fun x => f (x, v)) (Icc a b) ∧
      (∀ x ∈ Ioo a b, HasDerivWithinAt (fun y => f (y, v))
        (partialU D f (x, v)) (Ioi x) x) ∧
      IntervalIntegrable (fun x => partialU D f (x, v)) volume a b := by
  have hc : ContinuousOn (fun x => (x, v)) (Icc a b) :=
    (continuous_id.prodMk continuous_const).continuousOn
  refine ⟨hf.continuousOn.comp hc hDomain, ?_, ?_⟩
  · intro x hx
    have hd := (hf.differentiableOn one_ne_zero (x, v)
      (hDomain x ⟨hx.1.le, hx.2.le⟩)).hasFDerivWithinAt.comp_hasDerivWithinAt x
      ((hasDerivWithinAt_id x (Icc a b)).prodMk (hasDerivWithinAt_const x (Icc a b) v))
      hDomain
    have hd' : HasDerivWithinAt (fun y => f (y, v)) (partialU D f (x, v)) (Icc a b) x := hd
    exact (hd'.hasDerivAt (Icc_mem_nhds hx.1 hx.2)).hasDerivWithinAt
  · have hd : ContDiffOn ℝ 0 (partialU D f) D := Calc.contDiffOn_partialU hD hf
    exact (hd.continuousOn.comp hc hDomain).intervalIntegrable_of_Icc hab

/-- Graph node BD-R, calculus for BDFAM-CLOSE section 2.1(i):
a vertical slice varies by at most its length times a frozen derivative bound. -/
theorem chart_variation_V {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {u a b M : ℝ}
    (hab : a ≤ b) (hD : UniqueDiffOn ℝ D)
    (hDomain : ∀ x ∈ Icc a b, (u, x) ∈ D)
    (hf : ContDiffOn ℝ 1 f D)
    (hbound : ∀ x ∈ Icc a b, |partialV D f (u, x)| ≤ M) :
    |f (u, b) - f (u, a)| ≤ (b - a) * M := by
  have h := chart_slice_REG hab hD hDomain hf
  exact (BdFam.variation_le_integral hab h.1 h.2.1 h.2.2).trans
    (BdFam.integral_abs_le_length hab h.2.2 hbound)

/-- Graph node BD-R, calculus for BDFAM-CLOSE section 2.1(ii):
a horizontal slice varies by at most its length times a frozen derivative bound. -/
theorem chart_variation_U {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {v a b M : ℝ}
    (hab : a ≤ b) (hD : UniqueDiffOn ℝ D)
    (hDomain : ∀ x ∈ Icc a b, (x, v) ∈ D)
    (hf : ContDiffOn ℝ 1 f D)
    (hbound : ∀ x ∈ Icc a b, |partialU D f (x, v)| ≤ M) :
    |f (b, v) - f (a, v)| ≤ (b - a) * M := by
  have h := chart_slice_U_REG hab hD hDomain hf
  exact (BdFam.variation_le_integral hab h.1 h.2.1 h.2.2).trans
    (BdFam.integral_abs_le_length hab h.2.2 hbound)

end CriticalCollapse.BdFam.Source
