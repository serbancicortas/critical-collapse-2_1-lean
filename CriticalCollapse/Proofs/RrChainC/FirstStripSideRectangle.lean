module

public import CriticalCollapse.Proofs.RrChainC.FirstStripObjects

@[expose] public section

namespace CriticalCollapse.RrChainC
open Set Elem NCData Rrx294 RrChainA

/-- RR-64-B2-SIDES (RR-64-B-C23 §3.3 and §5.2). Along a fibre strictly
below the upper outgoing edge and away from the internal seam, the
fixed matching endpoint admits an outgoing one-sided rectangle inside
the same side of the prescribed strip. -/
theorem rr64b2Sides_sourceRectangle {c Λ eps uIn u v : ℝ}
    (hΛ : Λ < 0) (hc : cEps c eps ≠ 0) (he : 0 < eps)
    (hp : (u,v) ∈ firstStrip c Λ uIn eps)
    (hTop : v < epsilonSeam c Λ eps) (hSide : v ≠ uEps eps) :
    let t := uEps eps
    let b := inverseEpsilonCurve c Λ eps v
    u ≤ b ∧
    ∃ d > v, d ≤ epsilonSeam c Λ eps ∧
      Icc u b ×ˢ Icc v d ⊆ firstStrip c Λ uIn eps ∧
      ∀ w ∈ Icc v d, (w < t ↔ v < t) ∧ (t < w ↔ t < v) := by
  intro t b
  have ht := uEps_neg he
  have hvEnd : epsilonSeam c Λ eps < 0 :=
    vCurveEps_neg c Λ eps t hΛ hc ht
  have hv := hTop.trans hvEnd
  have hMono := rr64bW_curveStrictMono (c := c) (eps := eps) hΛ hc
  obtain ⟨hb,hCurve⟩ := rr64bW_inverseCurve (c := c) (eps := eps) hΛ hc hv
  have hub : u ≤ b := by
    apply (hMono.le_iff_le (hp.1.2.1.trans ht.le) hb.le).mp
    rw [hCurve]
    exact hp.1.2.2.1
  have hbt : b ≤ t := by
    apply (hMono.le_iff_le hb.le ht.le).mp
    rw [hCurve]
    exact hTop.le
  have rectangle {d : ℝ} (hd : d ≤ epsilonSeam c Λ eps) :
      Icc u b ×ˢ Icc v d ⊆ firstStrip c Λ uIn eps := by
    rintro ⟨s,w⟩ ⟨hs,hw⟩
    have hst := hs.2.trans hbt
    have hcv : vCurveEps c Λ eps s ≤ v := by
      rw [← hCurve]
      exact hMono.monotoneOn (hst.trans ht.le) hb.le hs.2
    exact ⟨⟨hp.1.1.trans hs.1,hst,hcv.trans hw.1,
      hw.2.trans (hd.trans hvEnd.le)⟩, hw.2.trans hd⟩
  refine ⟨hub,?_⟩
  rcases hSide.lt_or_gt with hbelow | habove
  · let d := (v+min (epsilonSeam c Λ eps) t)/2
    have hvMin : v < min (epsilonSeam c Λ eps) t := lt_min hTop hbelow
    have hdMin : d ≤ min (epsilonSeam c Λ eps) t := by dsimp [d]; linarith
    have hdt : d < t := (show d < min (epsilonSeam c Λ eps) t by dsimp [d]; linarith).trans_le
      (min_le_right _ _)
    have hdTop := hdMin.trans (min_le_left _ _)
    exact ⟨d, by dsimp [d]; linarith, hdTop, rectangle hdTop,
      fun w hw => ⟨iff_of_true (hw.2.trans_lt hdt) hbelow,
        iff_of_false (not_lt_of_ge (hw.2.trans hdt.le)) (not_lt_of_ge hbelow.le)⟩⟩
  · exact ⟨epsilonSeam c Λ eps,hTop,le_rfl,rectangle le_rfl,fun w hw =>
      ⟨iff_of_false (not_lt_of_ge (habove.le.trans hw.1)) (not_lt_of_ge habove.le),
        iff_of_true (habove.trans_le hw.1) habove⟩⟩

/-- RR-64-B2-SIDES (RR-F1-DOWNSTREAM T1, RR-64-B-C23 §3.3).
The outgoing change of coordinates takes the entire contained
rectangle to the corresponding rectangle in the corrected domain. -/
theorem rr64b2Sides_rectangleInOutgoingChart
    {D : Set (ℝ × ℝ)} {F : ℝ → ℝ} {u b v d : ℝ}
    (hvd : v ≤ d) (hcont : ContinuousOn F (Icc v d))
    (hmono : MonotoneOn F (Icc v d)) (hbox : Icc u b ×ˢ Icc v d ⊆ D) :
    Icc u b ×ˢ Icc (F v) (F d) ⊆ (fun p : ℝ × ℝ => (p.1,F p.2)) '' D := by
  rintro ⟨s,w⟩ ⟨hs,hw⟩
  have hImage := hcont.image_Icc_of_monotoneOn hvd hmono
  obtain ⟨z,hz,rfl⟩ : w ∈ F '' Icc v d := hImage ▸ hw
  exact ⟨(s,z),hbox ⟨hs,hz⟩,rfl⟩

end CriticalCollapse.RrChainC
