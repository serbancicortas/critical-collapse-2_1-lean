module

public import CriticalCollapse.Proofs.RrChainC.StripEnergyLine
public import CriticalCollapse.Proofs.RrChainC.StripRectangleIntegrals
public import CriticalCollapse.Proofs.Rrx294.ApproximateWithin
public import CriticalCollapse.Proofs.RiiEps.EdgeErrors

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set MeasureTheory Rrx294 DoubleNull

/-- Graph node STRIP2-B (STRIP2-CLOSE §2.5), analytic integration
step: the error wave transport and its zero outgoing datum imply E+D
is bounded by the source-square double integral on every closed
subrectangle. Integrability, tangential zero data and Fubini are derived
from the closed-strip regularity, with its actual within-domain partials.
This helper is instantiated by the actual solution error equation. -/
theorem strip2B_energyRectangle {uIn uEnd VEnd : ℝ}
    {ψ G : ℝ × ℝ → ℝ} (huIn : uIn < uEnd) (huEnd : uEnd < 0)
    (hVEnd : VEnd < 0) (hψ : ContDiffOn ℝ 2 ψ (strip2 uIn uEnd VEnd))
    (hG : ContinuousOn G (strip2 uIn uEnd VEnd))
    (hzero : ∀ t ∈ Icc VEnd 0, ψ (uEnd,t) = 0)
    (hode : ∀ p ∈ strip2 uIn uEnd VEnd,
      partialU (strip2 uIn uEnd VEnd) (partialV (strip2 uIn uEnd VEnd) ψ) p =
        partialV (strip2 uIn uEnd VEnd) ψ p/(2*|p.1|) + G p) :
    ∀ p ∈ strip2 uIn uEnd VEnd,
      (∫ t in VEnd..p.2, partialV (strip2 uIn uEnd VEnd) ψ (p.1,t)^2) +
        (∫ s in p.1..uEnd, ∫ t in VEnd..p.2,
          |s|⁻¹ * partialV (strip2 uIn uEnd VEnd) ψ (s,t)^2) ≤
      4*(∫ s in p.1..uEnd, ∫ t in VEnd..p.2, |s| * G (s,t)^2) := by
  let D := strip2 uIn uEnd VEnd
  have hD : UniqueDiffOn ℝ D := strip2_uniqueDiffOn huIn hVEnd
  have hv : ContDiffOn ℝ 1 (partialV D ψ) D := contDiffOn_partialV hψ hD
  intro p hp
  have hsub : Icc p.1 uEnd ×ˢ Icc VEnd p.2 ⊆ D := by
    intro q hq
    exact ⟨hp.1.trans hq.1.1,hq.1.2,hq.2.1,hq.2.2.trans hp.2.2.2⟩
  have hE : ContinuousOn (fun q : ℝ × ℝ => |q.1|⁻¹ * partialV D ψ q^2)
      (Icc p.1 uEnd ×ˢ Icc VEnd p.2) :=
    ((continuous_fst.abs.continuousOn.inv₀
      (fun q hq => (abs_pos.mpr (hq.1.2.trans_lt huEnd).ne).ne')).mul
        ((hv.continuousOn.mono hsub).pow 2))
  have hS : ContinuousOn (fun q : ℝ × ℝ => |q.1| * G q^2)
      (Icc p.1 uEnd ×ˢ Icc VEnd p.2) :=
    continuous_fst.abs.continuousOn.mul ((hG.mono hsub).pow 2)
  have hEint := strip2B_outerIntervalIntegrable hp.2.1 hp.2.2.1 hE
  have hSint := strip2B_outerIntervalIntegrable hp.2.1 hp.2.2.1 hS
  have hboundary : ContinuousOn (fun t => partialV D ψ (p.1,t)^2) (Icc VEnd p.2) :=
    (hv.continuousOn.pow 2).comp (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht => ⟨hp.1,hp.2.1,ht.1,ht.2.trans hp.2.2.2⟩)
  have hline : ∀ t ∈ Icc VEnd p.2,
      partialV D ψ (p.1,t)^2 +
        (∫ s in p.1..uEnd, |s|⁻¹ * partialV D ψ (s,t)^2) ≤
      4*(∫ s in p.1..uEnd, |s| * G (s,t)^2) := by
    intro t ht
    have hmap : ∀ s ∈ Icc p.1 uEnd, (s,t) ∈ D :=
      fun s hs => ⟨hp.1.trans hs.1,hs.2,ht.1,ht.2.trans hp.2.2.2⟩
    apply strip2B_energyLine hp.2.1 huEnd
      (hv.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn hmap)
      (hG.comp (continuous_id.prodMk continuous_const).continuousOn hmap)
    · exact RiiEps.vertical_zero_partial (D := D) (f := ψ) (u := uEnd) hVEnd
        (fun v hv => ⟨huIn.le,le_rfl,hv.1,hv.2⟩) hzero
        ⟨ht.1,ht.2.trans hp.2.2.2⟩
    · intro s hs
      have hd := (strip2_horizontalTrace (hmap s hs)
        ((hv (s,t) (hmap s hs)).differentiableWithinAt (by norm_num))).mono
          (Icc_subset_Icc hp.1 le_rfl)
      rw [hode (s,t) (hmap s hs)] at hd
      exact hd
  have hi := intervalIntegral.integral_mono_on (μ := volume) hp.2.2.1
    ((hboundary.intervalIntegrable_of_Icc hp.2.2.1).add hEint.2)
    (hSint.2.const_mul 4) hline
  rw [intervalIntegral.integral_add (hboundary.intervalIntegrable_of_Icc hp.2.2.1) hEint.2,
    intervalIntegral.integral_const_mul] at hi
  rw [← strip2B_rectangleSwap hp.2.1 hp.2.2.1 hE,
    ← strip2B_rectangleSwap hp.2.1 hp.2.2.1 hS] at hi
  exact hi

end CriticalCollapse.RrChainC
