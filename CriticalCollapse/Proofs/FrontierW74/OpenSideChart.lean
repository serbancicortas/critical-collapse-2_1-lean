module

public import CriticalCollapse.Proofs.Ria279.OpenRestrictionSix
public import CriticalCollapse.Proofs.RrChainC.FirstStripSideRectangle

@[expose] public section

namespace CriticalCollapse.FrontierW74

open Set GammaCe RrChainB

/-- Graph node RR-64-B2-SIDES (RR-64-B-C23 §3.3). The corrected image of
one physical open side is the corresponding open restriction of the whole
corrected strip. The first-order and mixed scalar reads supplied on the
whole strip therefore agree with the reads on that side. -/
theorem rr64b2Sides_correctedOpenRestriction
    {A G : Set (ℝ × ℝ)} {g : ℝ → ℝ} {J : Set ℝ} {s : ℝ}
    (hG : MapsTo Prod.snd G J) (hs : s ∈ J) (hg : StrictMonoOn g J) :
    let chart := fun p : ℝ × ℝ => (p.1,g p.2)
    let T := chart '' G
    let Oleft := Prod.snd ⁻¹' Iio (g s)
    let Oright := Prod.snd ⁻¹' Ioi (g s)
    (A = G ∩ Prod.snd ⁻¹' Iio s ∨ A = G ∩ Prod.snd ⁻¹' Ioi s) →
    ∃ O : Set (ℝ × ℝ), (O = Oleft ∨ O = Oright) ∧ IsOpen O ∧ chart '' A = T ∩ O ∧
      ∀ f : ℝ × ℝ → ℝ, ∀ q ∈ chart '' A,
        partialU (chart '' A) f q = partialU T f q ∧
        partialV (chart '' A) f q = partialV T f q ∧
        partialU (chart '' A) (partialV (chart '' A) f) q = partialU T (partialV T f) q := by
  intro chart T Oleft Oright hA
  have hRestrict {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hEq : chart '' A = T ∩ O)
      (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) (hq : q ∈ chart '' A) :
      partialU (chart '' A) f q = partialU T f q ∧
      partialV (chart '' A) f q = partialV T f q ∧
      partialU (chart '' A) (partialV (chart '' A) f) q = partialU T (partialV T f) q := by
    rw [hEq] at hq ⊢
    obtain ⟨hu,hv⟩ := Ria279.partials_inter_open6 (D := T) hO hq.2 f
    have hV : EqOn (partialV (T ∩ O) f) (partialV T f) (T ∩ O) :=
      fun x hx => (Ria279.partials_inter_open6 hO hx.2 f).2
    refine ⟨hu,hv,?_⟩
    rw [DoubleNull.partialU_congr hV hq]
    exact (Ria279.partials_inter_open6 hO hq.2 (partialV T f)).1
  rcases hA with hA | hA
  · have hO : IsOpen Oleft := isOpen_Iio.preimage continuous_snd
    have hEq : chart '' A = T ∩ Oleft := by
      rw [hA]
      ext q
      constructor
      · rintro ⟨p,hp,rfl⟩
        exact ⟨mem_image_of_mem chart hp.1,hg (hG hp.1) hs hp.2⟩
      · rintro ⟨⟨p,hp,rfl⟩,hsp⟩
        exact ⟨p,⟨hp,(hg.lt_iff_lt (hG hp) hs).1 hsp⟩,rfl⟩
    exact ⟨Oleft,Or.inl rfl,hO,hEq,hRestrict hO hEq⟩
  · have hO : IsOpen Oright := isOpen_Ioi.preimage continuous_snd
    have hEq : chart '' A = T ∩ Oright := by
      rw [hA]
      ext q
      constructor
      · rintro ⟨p,hp,rfl⟩
        exact ⟨mem_image_of_mem chart hp.1,hg hs (hG hp.1) hp.2⟩
      · rintro ⟨⟨p,hp,rfl⟩,hsp⟩
        exact ⟨p,⟨hp,(hg.lt_iff_lt hs (hG hp)).1 hsp⟩,rfl⟩
    exact ⟨Oright,Or.inr rfl,hO,hEq,hRestrict hO hEq⟩

/-- Graph node RR-64-B2-SIDES (RR-64-B-C23 §§3.3–3.4). A fixed outgoing
segment from the physical point to the matching curve stays on its
original open side after the integral renormalization. -/
theorem rr64b2Sides_correctedMatchingSegment
    {c Λ eps uIn u v : ℝ} {g : ℝ → ℝ}
    (hΛ : Λ < 0) (hc : NCData.cEps c eps ≠ 0) (he : 0 < eps)
    (hp : (u,v) ∈ RrChainC.firstStrip c Λ uIn eps)
    (hseam : v ≠ Elem.uEps eps) :
    let A := RrChainC.firstStrip c Λ uIn eps ∩
      (Prod.snd ⁻¹' (if v < Elem.uEps eps then Iio (Elem.uEps eps) else Ioi (Elem.uEps eps)))
    let chart := fun p : ℝ × ℝ => (p.1,g p.2)
    let s := RrChainC.inverseEpsilonCurve c Λ eps v
    u ≤ s ∧ ∀ t ∈ Icc u s, (t,g v) ∈ chart '' A := by
  intro A chart s
  have ht := Elem.uEps_neg he
  have hv := hp.2.trans_lt (NCData.vCurveEps_neg c Λ eps _ hΛ hc ht)
  obtain ⟨hs,hEq⟩ := RrChainC.rr64bW_inverseCurve hΛ hc hv
  have hmono := RrChainC.rr64bW_curveStrictMono (c := c) (eps := eps) hΛ hc
  have hus : u ≤ s := by
    apply (hmono.le_iff_le (hp.1.2.1.trans ht.le) hs.le).1
    rw [hEq]
    exact hp.1.2.2.1
  refine ⟨hus,?_⟩
  intro t hts
  refine ⟨(t,v),⟨RrChainC.rr64bW_segmentInStrip hΛ hc ht rfl hp.1 hp.2 hts,?_⟩,rfl⟩
  change v ∈ if v < Elem.uEps eps then Iio (Elem.uEps eps) else Ioi (Elem.uEps eps)
  rcases hseam.lt_or_gt with hlt | hgt
  · simpa only [ite_eq_left hlt] using (mem_Iio.mpr hlt)
  · simpa only [ite_eq_right hgt.not_gt] using (mem_Ioi.mpr hgt)

end CriticalCollapse.FrontierW74
