module

public import CriticalCollapse.Proofs.BnChainA.MarchingEdgeNorms
public import CriticalCollapse.Proofs.B0.Mono

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set B03265 GGGou2

/-- Graph node BNC09-Rp-LOC#marching:
the C2 radius bound on an actual closed L-edge follows from the same
within-domain radius norm that controls the partial rectangle. -/
theorem bnc09RpLoc_radius_edge_C2 {D : Set (ℝ × ℝ)}
    (hc : IsCompact D) (hu : UniqueDiffOn ℝ D) (hcl : D ⊆ closure (interior D))
    {r : ℝ × ℝ → ℝ} (cr : ContDiffOn ℝ 3 r D)
    {lo hi u : ℝ} (hlo : lo < hi)
    (hm : MapsTo (fun v => (u,v)) (Icc lo hi) D) :
    ∀ v ∈ Icc lo hi, ∀ j : ℕ, j ≤ 2 →
      |iteratedDerivWithin j (fun t => r (u,t)) (Icc lo hi) v| ≤
        Inv.fieldCkNorm 3 D r := by
  have hv (v : ℝ) (h : v ∈ Icc lo hi) :
      derivWithin (fun t => r (u,t)) (Icc lo hi) v=partialV D r (u,v) :=
    (B0.hasDerivWithinAt_vslice (cr.differentiableOn (by norm_num) _ (hm h))
      (fun t ht => hm ht)).derivWithin (uniqueDiffOn_Icc hlo v h)
  have cV : ContDiffOn ℝ 2 (partialV D r) D := DoubleNull.contDiffOn_partialV cr hu
  have hvv (v : ℝ) (h : v ∈ Icc lo hi) :
      iteratedDerivWithin 2 (fun t => r (u,t)) (Icc lo hi) v=
        partialV D (partialV D r) (u,v) := by
    have he : EqOn (derivWithin (fun t => r (u,t)) (Icc lo hi))
        (fun t => partialV D r (u,t)) (Icc lo hi) := fun t ht => hv t ht
    rw [show (2:ℕ)=1+1 from rfl,iteratedDerivWithin_succ,iteratedDerivWithin_one]
    rw [derivWithin_congr he (he h)]
    exact (B0.hasDerivWithinAt_vslice (cV.differentiableOn (by norm_num) _ (hm h))
      (fun t ht => hm ht)).derivWithin (uniqueDiffOn_Icc hlo v h)
  intro v h j hj
  have bound (w : List Bool) (hw : w.length ≤ 3) :=
    bnc0903_word_le_ckNorm hc hu hcl cr w hw (hm h)
  interval_cases j
  · simpa only [iteratedDerivWithin_zero,wordPartial] using bound [] (by decide)
  · simpa only [iteratedDerivWithin_one,hv v h,wordPartial] using bound [false] (by decide)
  · simpa only [hvv v h,wordPartial] using bound [false,false] (by decide)

end CriticalCollapse.BnChainA
