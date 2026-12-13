module

public import CriticalCollapse.Proofs.NonColl.SeamSweptPasting
public import CriticalCollapse.Proofs.RrChainC.FirstStripUpperEdge

@[expose] public section

namespace CriticalCollapse.NonColl

open Set NCData Elem Rrx294 RrChainC
open scoped Topology

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4).
The interiors of the physical strip and its strict outgoing sides
are dense in their respective domains, including at the lower corner,
the initial incoming edge, and the top outgoing edge. -/
theorem seamC3S1_firstStripOpenSidesDense
    {c Λ uIn eps : ℝ} (hΛ : Λ < 0) (hc : cEps c eps ≠ 0) (he : 0 < eps)
    (hIn : uIn < uEps eps) :
    let t := uEps eps
    let B := firstStrip c Λ uIn eps
    let S := B ∩ Prod.snd ⁻¹' Iio t
    let T := B ∩ Prod.snd ⁻¹' Ioi t
    B ⊆ closure (interior B) ∧ S ⊆ closure (interior S) ∧ T ⊆ closure (interior T) := by
  intro t B S T
  let C := vCurveEps c Λ eps
  let lo := C uIn
  let hi := epsilonSeam c Λ eps
  have ht : t < 0 := uEps_neg he
  have hhi : hi < 0 := vCurveEps_neg c Λ eps _ hΛ hc ht
  have hMono := rr64bW_curveStrictMono hΛ hc
  have hlh : lo < hi := hMono (hIn.trans ht).le ht.le hIn
  have hMiddle : ∀ p ∈ B, p.2 ∈ Ioo lo hi → p ∈ closure (interior B) := by
    intro p hp hv
    obtain ⟨l,hl⟩ := exists_between hv.1
    obtain ⟨h,hh⟩ := exists_between hv.2
    let W := Ioo l h
    have hW : W ⊆ Icc l h := Ioo_subset_Icc_self
    have hClosure : W ⊆ closure (interior W) :=
      Ioo_subset_closure_interior
    have hSide := (seamC3S1_firstStripBandCalculus hΛ hc he hIn.le hl.1 hh.2
      hW isOpen_Ioo.uniqueDiffOn hClosure).2
    exact (closure_mono (interior_mono inter_subset_left))
      (hSide (show p ∈ B ∩ Prod.snd ⁻¹' W from ⟨hp,hl.2,hh.1⟩))
  have hBelow : ∀ p ∈ B, p.2 < hi → p ∈ closure (interior B) := by
    intro p hp hpHi
    have hpL : lo ≤ p.2 :=
      (hMono.monotoneOn (hIn.trans ht).le (hp.1.2.1.trans ht.le) hp.1.1).trans hp.1.2.2.1
    rcases hpL.lt_or_eq with hlo | hlo
    · exact hMiddle p hp ⟨hlo,hpHi⟩
    have hNear : p.2 ∈ closure (Ioo lo hi) := by
      rw [closure_Ioo hlh.ne]
      exact ⟨hpL,hpHi.le⟩
    let f := fun v : ℝ => (p.1,v)
    have hf : Continuous f := continuous_const.prodMk continuous_id
    have hMap : MapsTo f (Ioo lo hi) (closure (interior B)) := by
      intro v hv
      have hcv : C p.1 ≤ v := hp.1.2.2.1.trans (hlo.symm.trans_lt hv.1).le
      exact hMiddle (f v) ⟨⟨hp.1.1,hp.1.2.1,hcv,(hv.2.trans hhi).le⟩,hv.2.le⟩ hv
    have h := hf.continuousAt.continuousWithinAt.mem_closure hNear hMap
    rw [closure_closure] at h
    exact h
  have hB : B ⊆ closure (interior B) := by
    intro p hp
    have hClose := rr64b2Sides_closureBelowUpperEdge hΛ hc he hIn hp
      (lo := p.2-1) (hi := p.2+1) (by constructor <;> linarith)
    exact (closure_minimal (fun q hq => hBelow q hq.1 hq.2.1) isClosed_closure) hClose
  have hSide {J : Set ℝ} (hJ : IsOpen J) :
      B ∩ Prod.snd ⁻¹' J ⊆ closure (interior (B ∩ Prod.snd ⁻¹' J)) := by
    let O : Set (ℝ × ℝ) := Prod.snd ⁻¹' J
    have hO : IsOpen O := hJ.preimage continuous_snd
    intro p hp
    have h := hO.closure_inter ⟨hB hp.1,hp.2⟩
    apply (closure_mono (s := interior B ∩ O) ?_) h
    exact interior_maximal (inter_subset_inter interior_subset Subset.rfl) (isOpen_interior.inter hO)
  exact ⟨hB,hSide isOpen_Iio,hSide isOpen_Ioi⟩

end CriticalCollapse.NonColl
