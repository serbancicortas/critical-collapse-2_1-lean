module

public import CriticalCollapse.Proofs.FrontierW74.OpenSideChart

@[expose] public section

namespace CriticalCollapse.FrontierW74

open Set Elem NCData Rrx294 RrChainC

/-- Graph node RR-64-B2-SIDES (RR-64-B-C23 §§3.3, 5.2–5.3). Each
proper initial subsegment of a fixed outgoing fibre admits a contained
transverse rectangle on the same open side, including on the upper
outgoing edge. The upper edge uses a left interval in the outgoing
label. -/
theorem rr64b2Sides_initialRectangles {c Λ eps uIn u v : ℝ}
    (hΛ : Λ < 0) (hc : cEps c eps ≠ 0) (he : 0 < eps)
    (hp : (u,v) ∈ firstStrip c Λ uIn eps) (hSide : v ≠ uEps eps) :
    let b := inverseEpsilonCurve c Λ eps v
    let A := firstStrip c Λ uIn eps ∩
      Prod.snd ⁻¹' (if v < uEps eps then Iio (uEps eps) else Ioi (uEps eps))
    ∀ t ∈ Ico u b, ∃ l d : ℝ, l < d ∧ v ∈ Icc l d ∧ Icc u t ×ˢ Icc l d ⊆ A := by
  intro b A t ht
  let a := uEps eps
  let top := epsilonSeam c Λ eps
  let f := vCurveEps c Λ eps
  have ha : a < 0 := uEps_neg he
  have htop : top < 0 := vCurveEps_neg c Λ eps a hΛ hc ha
  have hv := hp.2.trans_lt htop
  obtain ⟨hb,hbv⟩ := rr64bW_inverseCurve (c := c) (eps := eps) hΛ hc hv
  have hmono := rr64bW_curveStrictMono (c := c) (eps := eps) hΛ hc
  change f b = v at hbv
  have hb₀ : b < 0 := hb
  have hba : b ≤ a := (hmono.le_iff_le hb₀.le ha.le).mp (hbv.trans_le hp.2)
  have hta := ht.2.le.trans hba
  have htv : f t < v := by
    rw [← hbv]
    exact hmono (hta.trans ha.le) hb.le ht.2
  let l := if v < a then f t else (max (f t) a + v)/2
  have hlv : l < v := by
    dsimp only [l]
    split
    · exact htv
    · have hmax := max_lt htv (lt_of_le_of_ne (le_of_not_gt ‹¬ v < a›) hSide.symm)
      linarith
  have hfl : f t ≤ l := by
    dsimp only [l]
    split
    · exact le_rfl
    · have hmax := le_max_left (f t) a
      linarith
  refine ⟨l,v,hlv,⟨hlv.le,le_rfl⟩,?_⟩
  rintro ⟨s,w⟩ ⟨hs,hw⟩
  have hsa : s ≤ a := hs.2.trans hta
  have hsw : f s ≤ w :=
    (hmono.monotoneOn (hsa.trans ha.le) (hta.trans ha.le) hs.2).trans (hfl.trans hw.1)
  change (s,w) ∈ firstStrip c Λ uIn eps ∧ w ∈ (if v < a then Iio a else Ioi a)
  refine ⟨⟨⟨hp.1.1.trans hs.1,hsa,hsw,hw.2.trans hv.le⟩, hw.2.trans hp.2⟩,?_⟩
  by_cases hLeft : v < a
  · rw [ite_eq_left hLeft]
    exact hw.2.trans_lt hLeft
  · rw [ite_eq_right hLeft]
    have hav : a < v := lt_of_le_of_ne (le_of_not_gt hLeft) hSide.symm
    have hal : a < l := by
      dsimp only [l]
      rw [ite_eq_right hLeft]
      linarith only [hav, le_max_right (f t) a]
    exact hal.trans_le hw.1

/-- Graph node RR-64-B2-SIDES (RR-64-B-C23 §§3.3, 5.2–5.3). The
contained rectangles needed to differentiate the incoming integrals
are preserved by the corrected outgoing chart on either open side. -/
theorem rr64b2Sides_correctedInitialRectangles {c Λ eps uIn u v : ℝ}
    {g : ℝ → ℝ} {J : Set ℝ}
    (hΛ : Λ < 0) (hc : cEps c eps ≠ 0) (he : 0 < eps)
    (hp : (u,v) ∈ firstStrip c Λ uIn eps) (hSide : v ≠ uEps eps)
    (hRange : MapsTo Prod.snd (firstStrip c Λ uIn eps) J)
    (hCont : ContinuousOn g J) (hMono : StrictMonoOn g J) :
    let b := inverseEpsilonCurve c Λ eps v
    let A := firstStrip c Λ uIn eps ∩
      Prod.snd ⁻¹' (if v < uEps eps then Iio (uEps eps) else Ioi (uEps eps))
    let D := (fun p : ℝ × ℝ => (p.1,g p.2)) '' A
    u ≤ b ∧ (∀ t ∈ Icc u b, (t,g v) ∈ D) ∧
    ∀ t ∈ Ico u b, ∃ l d : ℝ, l < d ∧ g v ∈ Icc l d ∧ Icc u t ×ˢ Icc l d ⊆ D := by
  intro b A D
  obtain ⟨hub,hSeg⟩ := rr64b2Sides_correctedMatchingSegment (g := g) hΛ hc he hp hSide
  refine ⟨hub,hSeg,?_⟩
  intro t ht
  obtain ⟨l,d,hld,hv,hBox⟩ := rr64b2Sides_initialRectangles hΛ hc he hp hSide t ht
  have hSub : Icc l d ⊆ J := by
    intro w hw
    exact hRange (hBox (show (u,w) ∈ Icc u t ×ˢ Icc l d from ⟨⟨le_rfl,ht.1⟩,hw⟩)).1
  have hl := hSub (left_mem_Icc.mpr hld.le)
  have hd := hSub (right_mem_Icc.mpr hld.le)
  have hvJ := hSub hv
  exact ⟨g l,g d,hMono hl hd hld,
    ⟨hMono.monotoneOn hl hvJ hv.1,hMono.monotoneOn hvJ hd hv.2⟩,
    rr64b2Sides_rectangleInOutgoingChart hld.le (hCont.mono hSub) (hMono.monotoneOn.mono hSub) hBox⟩

end CriticalCollapse.FrontierW74
