module

public import CriticalCollapse.Proofs.Rrx294.ApproximateRegularity
public import CriticalCollapse.Proofs.Rrx294.ApproximateCalculus
public import CriticalCollapse.Proofs.DoubleNull.Calculus

@[expose] public section
namespace CriticalCollapse.Rrx294
open Set

/-- Graph node P:region-ii-epsilon-part-2-proposition#approximate-solution-strip
(arXiv v1 L.2712-2727): the source closed strip is the product of its two data intervals. -/
theorem strip2_eq_prod (uIn uEnd VEnd : ℝ) :
    strip2 uIn uEnd VEnd = Icc uIn uEnd ×ˢ Icc VEnd 0 := by
  ext p
  simp only [strip2, mem_ofPred_eq, mem_prod, mem_Icc, and_assoc]

/-- Graph node P:region-ii-epsilon-part-2-proposition#approximate-solution-strip
(arXiv v1 L.2712-2727): nondegenerate source intervals give unique within-domain derivatives. -/
theorem strip2_uniqueDiffOn {uIn uEnd VEnd : ℝ} (hu : uIn < uEnd) (hV : VEnd < 0) :
    UniqueDiffOn ℝ (strip2 uIn uEnd VEnd) := by
  rw [strip2_eq_prod]
  exact (uniqueDiffOn_Icc hu).prod (uniqueDiffOn_Icc hV)

/-- Graph node P:region-ii-epsilon-part-2-proposition#approximate-solution-strip
(arXiv v1 L.2718-2720): the horizontal source trace computes the frozen partialU. -/
theorem strip2_horizontalTrace {uIn uEnd VEnd u V : ℝ} {f : ℝ × ℝ → ℝ}
    (hp : (u,V) ∈ strip2 uIn uEnd VEnd)
    (hf : DifferentiableWithinAt ℝ f (strip2 uIn uEnd VEnd) (u,V)) :
    HasDerivWithinAt (fun s => f (s,V)) (partialU (strip2 uIn uEnd VEnd) f (u,V))
      (Icc uIn uEnd) u := by
  have hpath : HasDerivWithinAt (fun s : ℝ => ((s,V) : ℝ × ℝ))
      (1,0) (Icc uIn uEnd) u := by
    simpa using ((hasDerivWithinAt_id u (Icc uIn uEnd)).prodMk
      (hasDerivWithinAt_const u (Icc uIn uEnd) V))
  have hcone : ∀ s ∈ Icc uIn uEnd, (s,V) ∈ strip2 uIn uEnd VEnd :=
    fun s hs => ⟨hs.1,hs.2,hp.2.2.1,hp.2.2.2⟩
  exact hf.hasFDerivWithinAt.comp_hasDerivWithinAt u hpath hcone

/-- Graph node P:region-ii-epsilon-part-2-proposition#approximate-solution-strip
(arXiv v1 L.2718-2720): the gamma ODE uses exactly the frozen within-strip
partialU, including all four closed-strip edges. Data regularity is only within
its outgoing interval. -/
theorem approximateSolutionStrip_partialU_gamma {Λ a uIn uEnd VEnd : ℝ}
    {gEnd rVEnd : ℝ → ℝ} (ha : 0 ≤ a) (huIn : uIn < uEnd) (huEnd : uEnd < 0)
    (hG : ContDiffOn ℝ 1 gEnd (Icc VEnd 0))
    (hR : ContDiffOn ℝ 1 rVEnd (Icc VEnd 0))
    (hGp : ∀ V ∈ Icc VEnd 0, 0 < gEnd V) :
    ∀ p ∈ strip2 uIn uEnd VEnd,
      partialU (strip2 uIn uEnd VEnd) (stripGammaA Λ a uEnd gEnd) p =
        |p.1|⁻¹ * stripGammaA Λ a uEnd gEnd p *
          ((|Λ|/4)*|p.1|^2*stripGammaA Λ a uEnd gEnd p-a) := by
  intro p hp
  have hreg := (approximateSolutionStrip_geometricRegularity (Λ := Λ) (uIn := uIn) ha huEnd hG hR hGp).2.1
  have hdiff := (hreg p hp).differentiableWithinAt (by norm_num)
  have ht := strip2_horizontalTrace hp hdiff
  have hode := approximateSolutionStrip_gammaODE (Λ := Λ) ha hp.2.1 huEnd
    (hGp p.2 ⟨hp.2.2.1,hp.2.2.2⟩)
  have hm : Icc uIn uEnd ⊆ Iio (0 : ℝ) := fun _ hs => hs.2.trans_lt huEnd
  exact (uniqueDiffOn_Icc huIn p.1 ⟨hp.1,hp.2.1⟩).eq_deriv _ ht (hode.mono hm)

/-- Graph node P:region-ii-epsilon-part-2-proposition#approximate-solution-strip
(arXiv v1 L.2718-2720): the approximate outgoing radius logarithm obeys its
frozen within-strip transport equation, including the source endpoints. -/
theorem approximateSolutionStrip_partialU_logDvR {Λ a uIn uEnd VEnd : ℝ}
    {gEnd rVEnd : ℝ → ℝ} (ha : 0 ≤ a) (huIn : uIn < uEnd) (huEnd : uEnd < 0)
    (hG : ContDiffOn ℝ 1 gEnd (Icc VEnd 0))
    (hR : ContDiffOn ℝ 1 rVEnd (Icc VEnd 0))
    (hGp : ∀ V ∈ Icc VEnd 0, 0 < gEnd V)
    (hRp : ∀ V ∈ Icc VEnd 0, 0 < rVEnd V) :
    ∀ p ∈ strip2 uIn uEnd VEnd,
      partialU (strip2 uIn uEnd VEnd)
        (fun q => Real.log (stripDvRA Λ a uEnd gEnd rVEnd q)) p =
        -(|Λ|/4)*|p.1| *stripGammaA Λ a uEnd gEnd p := by
  intro p hp
  have hreg := (approximateSolutionStrip_geometricRegularity (Λ := Λ) (uIn := uIn) ha huEnd hG hR hGp).2.2
  have hpos : ∀ q ∈ strip2 uIn uEnd VEnd, 0 < stripDvRA Λ a uEnd gEnd rVEnd q := by
    intro q hq
    have hv : q.2 ∈ Icc VEnd 0 := ⟨hq.2.2.1,hq.2.2.2⟩
    have hInv := (approximateSolutionStrip_gamma_pos (Λ := Λ) ha hq.2.1 huEnd (hGp q.2 hv)).1
    exact mul_pos (hRp q.2 hv) (div_pos hInv
      (div_pos (Real.rpow_pos_of_pos (abs_pos.mpr huEnd.ne) _) (hGp q.2 hv)))
  have hlogreg := hreg.log (fun q hq => (hpos q hq).ne')
  have ht := strip2_horizontalTrace hp ((hlogreg p hp).differentiableWithinAt (by norm_num))
  have hv : p.2 ∈ Icc VEnd 0 := ⟨hp.2.2.1,hp.2.2.2⟩
  have hode := approximateSolutionStrip_dvRODE (Λ := Λ) ha hp.2.1 huEnd
    (hGp p.2 hv) (hRp p.2 hv)
  have hm : Icc uIn uEnd ⊆ Iio (0 : ℝ) := fun _ hs => hs.2.trans_lt huEnd
  exact (uniqueDiffOn_Icc huIn p.1 ⟨hp.1,hp.2.1⟩).eq_deriv _ ht (hode.mono hm)

end CriticalCollapse.Rrx294
