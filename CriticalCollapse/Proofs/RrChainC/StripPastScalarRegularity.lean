module

public import CriticalCollapse.Proofs.RrChainC.StripBootstrapContinuity
public import CriticalCollapse.Proofs.DoubleNull.Calculus
public import CriticalCollapse.Proofs.Rrx294.StripBootstrap

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set MeasureTheory Rrx294 DoubleNull

/-- Graph node STRIP2-B (STRIP2-CLOSE §§2.2, 2.10): the actual
backward characteristic rectangles provide both data projections
on the same solution domain. The scalar approximation and error
are C² there, and the normalized scalar energies are continuous. -/
theorem strip2B_scalarPastRegularity {S : Set (ℝ × ℝ)} {uIn uEnd VEnd a d1 d2 : ℝ}
    {φ : ℝ × ℝ → ℝ} (hEnd : uEnd < 0) (hS : S ⊆ strip2 uIn uEnd VEnd)
    (hpast : ∀ p ∈ S, Icc p.1 uEnd ×ˢ Icc VEnd p.2 ⊆ S)
    (hDiff : UniqueDiffOn ℝ S) (hφ : ContDiffOn ℝ 2 φ S) :
    let ψ := stripPsi uEnd VEnd φ
    let f := partialU S ψ
    let g := partialV S ψ
    ContDiffOn ℝ 2 ψ S ∧
    ContinuousOn (fun p =>
      ((∫ t in VEnd..p.2, g (p.1,t)^2) +
        (∫ s in p.1..uEnd, ∫ t in VEnd..p.2, |s|⁻¹ * g (s,t)^2)) / |p.1|^d1) S ∧
    ContinuousOn (fun p => (∫ s in p.1..uEnd, |s|^a*f (s,p.2)^2) / |p.1|^d2) S := by
  intro ψ f g
  have hi : MapsTo (fun p : ℝ × ℝ => (p.1,VEnd)) S S := fun p hp =>
    hpast p hp ⟨⟨le_rfl,(hS hp).2.1⟩,⟨le_rfl,(hS hp).2.2.1⟩⟩
  have ho : MapsTo (fun p : ℝ × ℝ => (uEnd,p.2)) S S := fun p hp =>
    hpast p hp ⟨⟨(hS hp).2.1,le_rfl⟩,⟨(hS hp).2.2.1,le_rfl⟩⟩
  have hneg (p : ℝ × ℝ) (hp : p ∈ S) : p.1 < 0 := (hS hp).2.1.trans_lt hEnd
  have hden : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => |p.1|) S :=
    contDiff_fst.neg.contDiffOn.congr (fun p hp => abs_of_neg (hneg p hp))
  have hquot : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => |uEnd|/|p.1|) S :=
    contDiffOn_const.div hden (fun p hp => (abs_pos.mpr (hneg p hp).ne).ne')
  have hroot := hquot.sqrt (fun p hp =>
    (div_pos (abs_pos.mpr hEnd.ne) (abs_pos.mpr (hneg p hp).ne)).ne')
  have hφa : ContDiffOn ℝ 2 (stripPhiA uEnd VEnd φ) S :=
    (hφ.comp (contDiff_fst.prodMk contDiff_const).contDiffOn hi).add
      (hroot.mul ((hφ.comp (contDiff_const.prodMk contDiff_snd).contDiffOn ho).sub contDiffOn_const))
  have hψ : ContDiffOn ℝ 2 ψ S := hφ.sub hφa
  exact ⟨hψ, strip2B_energyFunctionalsContinuous hEnd hS hpast
    (contDiffOn_partialU (n := 1) hψ hDiff).continuousOn
    (contDiffOn_partialV (n := 1) hψ hDiff).continuousOn⟩

end CriticalCollapse.RrChainC
