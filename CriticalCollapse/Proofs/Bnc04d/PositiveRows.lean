module

public import CriticalCollapse.Proofs.Bnc04d.GeometricRows

@[expose] public section

namespace CriticalCollapse.Bnc04d

open Set Filter Topology MeasureTheory Bnc04b Bnc04c

/-- Graph node BNC09-04: positive geometric
kernel extensions preserve pointwise inequalities on arbitrary bounded inputs. -/
theorem bnc0904_kernelFunctional_mono {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (k : α → ℝ) (hk : Integrable k μ) (hn : 0 ≤ᵐ[μ] k)
    {f g : BoundedFields α} (hfg : ∀ x, f x ≤ g x) :
    kernelFunctional μ k hk hn f ≤ kernelFunctional μ k hk hn g := by
  have := bnc0904_kernelMeasure_finite hk hn
  exact bnc0904_rowFunctional_mono (kernelMeasure μ k) hfg

/-- Graph node BNC09-04: a positive extended
geometric row obeys arbitrary pointwise majorants, without a measurability
hypothesis on the input field. -/
theorem bnc0904_kernelFunctional_abs_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (k : α → ℝ) (hk : Integrable k μ) (hn : 0 ≤ᵐ[μ] k)
    {f g : BoundedFields α} (hfg : ∀ x, |f x| ≤ g x) :
    |kernelFunctional μ k hk hn f| ≤ kernelFunctional μ k hk hn g := by
  apply abs_le.mpr
  constructor
  · have hh := bnc0904_kernelFunctional_mono μ k hk hn (f := -g) (g := f)
      (fun x => (abs_le.mp (hfg x)).1)
    simpa only [map_neg,neg_le] using hh
  · exact bnc0904_kernelFunctional_mono μ k hk hn (fun x => (abs_le.mp (hfg x)).2)

/-- Graph node BNC09-04: every genuine geometric
row preserves absolute majorization on the unrestricted sup-norm carrier. -/
theorem bnc0904_geometricRow_abs_le {uEdge η m M q lambda : ℝ}
    (hη : 0 < η) {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M)
    (vertical : Bool) (hq : 0 < q) (hlambda : 0 ≤ lambda)
    {f G : QuadrantFields uEdge η} (hfg : ∀ x, |f x| ≤ G x)
    (p : bncPuncturedQuadrant uEdge η) :
    |geometricRow hη g vertical hq hlambda f p| ≤
      geometricRow hη g vertical hq hlambda G p := by
  rw [bnc0904_geometricRow_apply,bnc0904_geometricRow_apply]
  unfold geometricRowFunctional
  simp only [ContinuousLinearMap.comp_apply]
  exact bnc0904_kernelFunctional_abs_le _ _ _ _
    (fun t => hfg (characteristicMap uEdge η vertical p t))

/-- Graph node BNC09-04: pointwise majorization
of an arbitrary bounded field transfers to an ordinary weighted integral of
a continuous characteristic majorant. This is the composition norm step. -/
theorem bnc0904_geometricRow_integral_majorant {uEdge η m M q lambda : ℝ}
    (hη : 0 < η) {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M)
    (vertical : Bool) (hq : 0 < q) (hlambda : 0 ≤ lambda)
    {f G : QuadrantFields uEdge η} (hfg : ∀ x, |f x| ≤ G x)
    (p : bncPuncturedQuadrant uEdge η)
    (hG : ContinuousOn (fun t => G (characteristicMap uEdge η vertical p t))
      (Ioo 0 (characteristicLength uEdge vertical p))) :
    |geometricRow hη g vertical hq hlambda f p| ≤
      ∫ t in (0:ℝ)..characteristicLength uEdge vertical p,
        characteristicKernel uEdge η r vertical p q lambda t *
          G (characteristicMap uEdge η vertical p t) := by
  have hh := bnc0904_geometricRow_abs_le hη g vertical hq hlambda hfg p
  rw [bnc0904_geometricRow_integral hη g vertical hq hlambda G p
    (bnc0904_geometricRow_integrable hη g vertical hq hlambda G p hG)] at hh
  exact hh

end CriticalCollapse.Bnc04d
