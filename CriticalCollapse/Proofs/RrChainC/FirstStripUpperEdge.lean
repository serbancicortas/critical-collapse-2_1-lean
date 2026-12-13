module

public import CriticalCollapse.Proofs.RrChainC.FirstStripObjects

@[expose] public section

namespace CriticalCollapse.RrChainC
open Set NCData Elem Rrx294 RrChainA

/-- RR-64-B2-SIDES (RR-64-B-C23 §3.3). A point of the prescribed
strip is approached from fibres strictly below the upper edge within
any open outgoing interval containing the point. This includes the
corner where the matching curve meets the upper edge. -/
theorem rr64b2Sides_closureBelowUpperEdge {c Λ eps uIn lo hi : ℝ}
    (hΛ : Λ < 0) (hc : cEps c eps ≠ 0) (he : 0 < eps) (hIn : uIn < uEps eps)
    {p : ℝ × ℝ} (hp : p ∈ firstStrip c Λ uIn eps) (hSide : p.2 ∈ Ioo lo hi) :
    p ∈ closure {q ∈ firstStrip c Λ uIn eps |
      q.2 < epsilonSeam c Λ eps ∧ q.2 ∈ Ioo lo hi} := by
  let t := uEps eps
  let C := vCurveEps c Λ eps
  let z := epsilonSeam c Λ eps
  let S := {q ∈ firstStrip c Λ uIn eps | q.2 < z ∧ q.2 ∈ Ioo lo hi}
  have ht : t < 0 := uEps_neg he
  have hz : z < 0 := vCurveEps_neg c Λ eps t hΛ hc ht
  have hMono : StrictMonoOn C (Iic 0) := rr64bW_curveStrictMono hΛ hc
  have hpZ : p.2 ≤ z := hp.2
  rcases hpZ.lt_or_eq with hpZ | hpZ
  · exact subset_closure (show p ∈ S from ⟨hp,hpZ,hSide⟩)
  have hpT : p.1 ≤ t := hp.1.2.1
  have hloZ : lo < z := hpZ ▸ hSide.1
  have hzhi : z < hi := hpZ ▸ hSide.2
  rcases hpT.lt_or_eq with hpT | hpT
  · let l := max (C p.1) lo
    have hlz : l < z :=
      max_lt (hMono (hpT.trans ht).le ht.le hpT) hloZ
    let f := fun v : ℝ => (p.1,v)
    have hf : Continuous f := continuous_const.prodMk continuous_id
    have hzcl : z ∈ closure (Ioo l z) := by
      rw [closure_Ioo hlz.ne]
      exact ⟨hlz.le,le_rfl⟩
    have hMap : MapsTo f (Ioo l z) S := by
      intro w hw
      have hCw : C p.1 ≤ w := (le_max_left _ _).trans hw.1.le
      have hlw : lo < w := (le_max_right _ _).trans_lt hw.1
      exact ⟨⟨⟨hp.1.1,hpT.le,hCw,(hw.2.trans hz).le⟩,hw.2.le⟩,
        hw.2,hlw,hw.2.trans hzhi⟩
    have hfz : f z ∈ closure S := hf.continuousAt.continuousWithinAt.mem_closure hzcl hMap
    rw [show f z = p from Prod.ext rfl hpZ.symm] at hfz
    exact hfz
  · let f := fun u : ℝ => (u,C u)
    have hContC : Continuous C := by
      change Continuous (vCurveEps c Λ eps)
      have hEq : vCurveEps c Λ eps = fun u => -(curveCoeffEps c Λ eps * |u|^((cEps c eps)^2+2)) :=
        funext (rrP_curveFormula hc)
      rw [hEq]
      exact (continuous_const.mul (continuous_abs.rpow_const fun _ => Or.inr (by positivity))).neg
    have hf : Continuous f := continuous_id.prodMk hContC
    have htcl : t ∈ closure (Ico uIn t) := by
      rw [closure_Ico hIn.ne]
      exact ⟨hIn.le,le_rfl⟩
    have hMap : MapsTo f (Ico uIn t) {q ∈ firstStrip c Λ uIn eps | q.2 < z} := by
      intro u hu
      have hCz : C u < z := hMono (hu.2.trans ht).le ht.le hu.2
      exact ⟨⟨⟨hu.1,hu.2.le,le_rfl,(hCz.trans hz).le⟩,hCz.le⟩,hCz⟩
    have hfT : f t = p := Prod.ext hpT.symm hpZ.symm
    have hCl : p ∈ closure {q ∈ firstStrip c Λ uIn eps | q.2 < z} := by
      rw [← hfT]
      exact hf.continuousAt.continuousWithinAt.mem_closure htcl hMap
    apply mem_closure_iff.mpr
    intro U hU hpU
    let O : Set (ℝ × ℝ) := Prod.snd ⁻¹' Ioo lo hi
    have hO : IsOpen O := isOpen_Ioo.preimage continuous_snd
    obtain ⟨q,⟨hqU,hqO⟩,hq⟩ :=
      mem_closure_iff.mp hCl (U ∩ O) (hU.inter hO) ⟨hpU,hSide⟩
    exact ⟨q,hqU,hq.1,hq.2,hqO⟩

/-- RR-64-B2-SIDES (RR-64-B-C23 §3.3). A uniform fibre estimate
persists at the upper edge whenever the measured jet and its weight
have continuous within-side values there. -/
theorem rr64b2Sides_boundAtUpperEdge {c Λ eps uIn lo hi : ℝ}
    (hΛ : Λ < 0) (hc : cEps c eps ≠ 0) (he : 0 < eps) (hIn : uIn < uEps eps)
    {p : ℝ × ℝ} (hp : p ∈ firstStrip c Λ uIn eps) (hSide : p.2 ∈ Ioo lo hi)
    {jet weight : ℝ × ℝ → ℝ} :
    let side := {q ∈ firstStrip c Λ uIn eps | q.2 ∈ Ioo lo hi}
    ContinuousWithinAt jet side p →
    ContinuousWithinAt weight side p →
    (∀ q ∈ side, q.2 < epsilonSeam c Λ eps → |jet q| ≤ weight q) →
    |jet p| ≤ weight p := by
  intro side hJet hWeight hBound
  have hCl := rr64b2Sides_closureBelowUpperEdge hΛ hc he hIn hp hSide
  have hSub : {q ∈ firstStrip c Λ uIn eps |
      q.2 < epsilonSeam c Λ eps ∧ q.2 ∈ Ioo lo hi} ⊆ side :=
    fun _ hq => ⟨hq.1,hq.2.2⟩
  exact ContinuousWithinAt.closure_le hCl (hJet.abs.mono hSub) (hWeight.mono hSub)
    (fun q hq => hBound q (hSub hq) hq.2.1)

/-- RR-64-B2-SIDES (RR-F1-DOWNSTREAM T1 and RR-64-B-C23 §3.3).
The same upper-edge extension holds for jets evaluated on the image
of the physical strip under the outgoing chart. -/
theorem rr64b2Sides_chartBoundAtUpperEdge {c Λ eps uIn lo hi : ℝ}
    (hΛ : Λ < 0) (hc : cEps c eps ≠ 0) (he : 0 < eps) (hIn : uIn < uEps eps)
    {p : ℝ × ℝ} (hp : p ∈ firstStrip c Λ uIn eps) (hSide : p.2 ∈ Ioo lo hi)
    {F : ℝ → ℝ} (hF : ContinuousOn F (Ioo lo hi)) {jet weight : ℝ × ℝ → ℝ} :
    let side := {q ∈ firstStrip c Λ uIn eps | q.2 ∈ Ioo lo hi}
    let chart := fun q : ℝ × ℝ => (q.1,F q.2)
    ContinuousWithinAt jet (chart '' side) (chart p) →
    ContinuousWithinAt weight (chart '' side) (chart p) →
    (∀ q ∈ side, q.2 < epsilonSeam c Λ eps → |jet (chart q)| ≤ weight (chart q)) →
    |jet (chart p)| ≤ weight (chart p) := by
  intro side chart hJet hWeight hBound
  have hSnd : MapsTo Prod.snd side (Ioo lo hi) := fun _ hq => hq.2
  have hChart : ContinuousOn chart side :=
    continuous_fst.continuousOn.prodMk (hF.comp continuous_snd.continuousOn hSnd)
  have hChartAt := hChart p ⟨hp,hSide⟩
  have hMap : MapsTo chart side (chart '' side) := fun q hq => mem_image_of_mem chart hq
  exact rr64b2Sides_boundAtUpperEdge hΛ hc he hIn hp hSide
    (hJet.comp hChartAt hMap) (hWeight.comp hChartAt hMap) hBound

end CriticalCollapse.RrChainC
