module

public import CriticalCollapse.Proofs.Rrx294.ApproximateWithin
public import CriticalCollapse.Proofs.Rrx294.ScalarTransport
public import CriticalCollapse.Proofs.GammaCe.GammaFormula

@[expose] public section
namespace CriticalCollapse.Rrx294
open Set

/-- Graph node P:region-ii-epsilon-part-2-proposition#approximate-solution-strip
(arXiv v1 L.2726-2727): the frozen outgoing partial of the source approximate
scalar is its explicit square-root-scaled outgoing datum, up to the closed edges. -/
theorem approximateSolutionStrip_partialV_scalar {uIn uEnd VEnd : ℝ}
    {φ : ℝ × ℝ → ℝ} (huEnd : uEnd < 0) (hVEnd : VEnd < 0)
    (hU : ContDiffOn ℝ 1 (fun u => φ (u,VEnd)) (Icc uIn uEnd))
    (hV : ContDiffOn ℝ 1 (fun V => φ (uEnd,V)) (Icc VEnd 0)) :
    ∀ p ∈ strip2 uIn uEnd VEnd,
      partialV (strip2 uIn uEnd VEnd) (stripPhiA uEnd VEnd φ) p =
        Real.sqrt (|uEnd|/|p.1|) * derivWithin (fun t => φ (uEnd,t)) (Icc VEnd 0) p.2 := by
  intro p hp
  have hreg := approximateSolutionStrip_scalarRegularity (uIn := uIn) huEnd hU hV
  have hcone : ∀ v ∈ Icc VEnd 0, (p.1,v) ∈ strip2 uIn uEnd VEnd :=
    fun v hv => ⟨hp.1,hp.2.1,hv.1,hv.2⟩
  have ht := GammaCe.trace_hasDerivWithinAt hcone
    ((hreg p hp).differentiableWithinAt (by norm_num))
  have he := ht.derivWithin (uniqueDiffOn_Icc hVEnd p.2 ⟨hp.2.2.1,hp.2.2.2⟩)
  exact he.symm.trans (by
    simp only [stripPhiA,derivWithin_const_add,derivWithin_const_mul_field,derivWithin_sub_const])

/-- Graph node P:region-ii-epsilon-part-2-proposition#approximate-solution-strip
(arXiv v1 L.2726-2727): the explicit scalar solves the source approximate wave
system with both frozen within-strip partials. Only C2 data on the two closed
characteristic intervals are used, and every edge is included. -/
theorem approximateSolutionStrip_scalarWave {uIn uEnd VEnd : ℝ}
    {φ : ℝ × ℝ → ℝ} (huIn : uIn < uEnd) (huEnd : uEnd < 0) (hVEnd : VEnd < 0)
    (hU : ContDiffOn ℝ 2 (fun u => φ (u,VEnd)) (Icc uIn uEnd))
    (hV : ContDiffOn ℝ 2 (fun V => φ (uEnd,V)) (Icc VEnd 0)) :
    ∀ p ∈ strip2 uIn uEnd VEnd,
      2 * partialU (strip2 uIn uEnd VEnd)
          (partialV (strip2 uIn uEnd VEnd) (stripPhiA uEnd VEnd φ)) p =
        |p.1|⁻¹ * partialV (strip2 uIn uEnd VEnd) (stripPhiA uEnd VEnd φ) p := by
  intro p hp
  let D := strip2 uIn uEnd VEnd
  let f := stripPhiA uEnd VEnd φ
  have hreg : ContDiffOn ℝ 2 f D := approximateSolutionStrip_scalarRegularity huEnd hU hV
  have hD : UniqueDiffOn ℝ D := strip2_uniqueDiffOn huIn hVEnd
  have hpart : ContDiffOn ℝ 1 (partialV D f) D := DoubleNull.contDiffOn_partialV hreg hD
  have ht := strip2_horizontalTrace hp ((hpart p hp).differentiableWithinAt (by norm_num))
  have hpI : p.1 ∈ Icc uIn uEnd := ⟨hp.1,hp.2.1⟩
  have hp0 : p.1 < 0 := hp.2.1.trans_lt huEnd
  have htrans := approximateSolutionStrip_scalarTransport (uEnd := uEnd) (VEnd := VEnd)
    (u := p.1) (V := p.2) φ (Icc VEnd 0) huEnd hp0
  have hpoint : ∀ s ∈ Icc uIn uEnd,
      partialV D f (s,p.2) =
        derivWithin (fun t => stripPhiA uEnd VEnd φ (s,t)) (Icc VEnd 0) p.2 := by
    intro s hs
    have hh := approximateSolutionStrip_partialV_scalar huEnd hVEnd
      (hU.of_le (by norm_num)) (hV.of_le (by norm_num)) (s,p.2)
      ⟨hs.1,hs.2,hp.2.2.1,hp.2.2.2⟩
    exact hh.trans (by
      simp only [stripPhiA,derivWithin_const_add,derivWithin_const_mul_field,derivWithin_sub_const])
  have hm : Icc uIn uEnd ⊆ Iio (0 : ℝ) := fun _ hs => hs.2.trans_lt huEnd
  have hc := (htrans.mono hm).congr hpoint (hpoint p.1 hpI)
  have he := (uniqueDiffOn_Icc huIn p.1 hpI).eq_deriv _ ht hc
  rw [← hpoint p.1 hpI] at he
  change 2 * partialU D (partialV D f) p = |p.1|⁻¹ * partialV D f p
  rw [he]
  ring

end CriticalCollapse.Rrx294
