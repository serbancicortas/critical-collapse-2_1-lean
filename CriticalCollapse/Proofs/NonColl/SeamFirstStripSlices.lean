module

public import CriticalCollapse.Proofs.RrChainC.FirstStripObjects

@[expose] public section

namespace CriticalCollapse.NonColl

open Set Filter NCData Elem Rrx294 RrChainC
open scoped Topology

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4, active slices).
In the original double-null coordinates, the closed incoming segment
reaches the matching curve on either open side of the seam. Its open
part lies in the interior of the side domain. Here J can be either
open half-line cut out by the seam. -/
theorem seamC3S1_firstStripContainedSlice {c Λ uIn ε : ℝ}
    (hΛ : Λ < 0) (hc : cEps c ε ≠ 0) (hε : 0 < ε)
    {J : Set ℝ} (hJ : IsOpen J) {p : ℝ × ℝ}
    (hp : p ∈ firstStrip c Λ uIn ε) (hv : p.2 < epsilonSeam c Λ ε) (hvJ : p.2 ∈ J) :
    let endpoint := inverseEpsilonCurve c Λ ε p.2
    let side := firstStrip c Λ uIn ε ∩ Prod.snd ⁻¹' J
    (p.1 ≤ endpoint ∧ endpoint ≤ uEps ε) ∧
      MapsTo (fun t : ℝ => (t,p.2)) (Icc p.1 endpoint) side ∧
      MapsTo (fun t : ℝ => (t,p.2)) (Ioo p.1 endpoint) (interior side) := by
  intro endpoint side
  have hEnd := uEps_neg hε
  have hvEnd : epsilonSeam c Λ ε < 0 := vCurveEps_neg c Λ ε _ hΛ hc hEnd
  have hv0 := hv.trans hvEnd
  obtain ⟨huC, hcurveC⟩ := rr64bW_inverseCurve hΛ hc hv0
  have hmono := rr64bW_curveStrictMono hΛ hc
  have htCurve : Continuous (vCurveEps c Λ ε) := by
    have hformula : vCurveEps c Λ ε = fun u =>
        -(curveCoeffEps c Λ ε * |u| ^ ((cEps c ε)^2 + 2)) :=
      funext (RrChainA.rrP_curveFormula hc)
    rw [hformula]
    exact (continuous_const.mul
      ((Real.continuous_rpow_const (by positivity)).comp continuous_abs)).neg
  have hclosed : MapsTo (fun t : ℝ => (t,p.2)) (Icc p.1 endpoint) side := by
    intro t ht
    exact ⟨rr64bW_segmentInStrip hΛ hc hEnd rfl hp.1 hp.2 ht, hvJ⟩
  have hle : p.1 ≤ endpoint := by
    by_contra! hlt
    have hneg : p.1 < 0 := hp.1.2.1.trans_lt hEnd
    have hlt' := hmono huC.le hneg.le hlt
    rw [hcurveC] at hlt'
    exact (not_lt_of_ge hp.1.2.2.1) hlt'
  have hmem := hclosed (show endpoint ∈ Icc p.1 endpoint from ⟨hle, le_rfl⟩)
  refine ⟨⟨hle, hmem.1.1.2.1⟩, hclosed, ?_⟩
  intro t ht
  have htIn : uIn < t := hp.1.1.trans_lt ht.1
  have htEnd : t < uEps ε := ht.2.trans_le hmem.1.1.2.1
  have htCurve' : vCurveEps c Λ ε t < p.2 :=
    (hmono (ht.2.trans huC).le huC.le ht.2).trans_eq hcurveC
  let O : Set (ℝ × ℝ) :=
    {q | uIn < q.1} ∩ {q | q.1 < uEps ε} ∩
    {q | vCurveEps c Λ ε q.1 < q.2} ∩ {q | q.2 < epsilonSeam c Λ ε} ∩ Prod.snd ⁻¹' J
  have hO : IsOpen O :=
    ((((isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_fst continuous_const)).inter
      (isOpen_lt (htCurve.comp continuous_fst) continuous_snd)).inter
      (isOpen_lt continuous_snd continuous_const)).inter (hJ.preimage continuous_snd)
  have hsub : O ⊆ side := by
    rintro q ⟨⟨⟨⟨hq₁,hq₂⟩,hq₃⟩,hq₄⟩,hqJ⟩
    exact ⟨⟨⟨hq₁.le, hq₂.le, hq₃.le, (hq₄.trans hvEnd).le⟩, hq₄.le⟩, hqJ⟩
  exact interior_maximal hsub hO ⟨⟨⟨⟨htIn, htEnd⟩, htCurve'⟩, hv⟩, hvJ⟩

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4, moving-slice convergence).
At a fixed incoming coordinate strictly between the endpoints of the
limiting segment, the moving slice remains in its side. The limiting
point itself may be on the excluded seam. -/
theorem seamC3S1_firstStripMovingSlice {c Λ uIn ε : ℝ}
    (hΛ : Λ < 0) (hc : cEps c ε ≠ 0) (hε : 0 < ε)
    {J : Set ℝ} {p : ℝ × ℝ}
    (hp : p ∈ firstStrip c Λ uIn ε) (hv : p.2 < epsilonSeam c Λ ε)
    {t : ℝ} (ht : t ∈ Ioo p.1 (inverseEpsilonCurve c Λ ε p.2)) :
    let side := firstStrip c Λ uIn ε ∩ Prod.snd ⁻¹' J
    ∀ᶠ q in 𝓝[side] p, (t,q.2) ∈ side := by
  intro side
  have hmaps := (seamC3S1_firstStripContainedSlice hΛ hc hε isOpen_univ hp hv
    (mem_univ p.2)).2.2
  have htp : (t,p.2) ∈ interior (firstStrip c Λ uIn ε) := by
    simpa only [preimage_univ, inter_univ] using hmaps ht
  have hnear : ∀ᶠ q in 𝓝 p, (t,q.2) ∈ firstStrip c Λ uIn ε :=
    (continuous_const.prodMk continuous_snd).continuousAt.eventually_mem
      (mem_interior_iff_mem_nhds.mp htp)
  filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with q hq hqs
  exact ⟨hq, hqs.2⟩

end CriticalCollapse.NonColl
