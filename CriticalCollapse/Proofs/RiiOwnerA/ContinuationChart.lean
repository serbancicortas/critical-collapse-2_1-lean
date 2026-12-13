module

public import CriticalCollapse.Proofs.RiiOwnerA.ContinuationBoundary
public import CriticalCollapse.Proofs.RiiOwnerA.ContinuationExtension

@[expose] public section

namespace CriticalCollapse.RiiOwnerA

open Set Geom LocRi191 Gcc258 CentreExt Riixi300

/-- Graph node RII-BC (RII-MAIN-GAPS §6.1–6.2): the actual compact
development has a chart carrier with unique within-domain derivatives.
All maps and source-past properties needed by the four functional continuity
and sublevel lemmas are constructed from the relative openness of the
development, without an assumed chart-regularity package. -/
theorem riiBc_cut_chart {n : ℕ} (hn : 4 ≤ n) {c Λ uIn s t η : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0)
    (hst : s < t) (ht : t < 0) (hη : 0 < η)
    (hcorner : (uIn,s) ∈ regionII c Λ uIn) (hstrict : vCurve c Λ uIn < s)
    (hcurve : ∀ u ∈ Ico uIn 0, u < vCurve c Λ u)
    {XL : ℝ → ℝ × ℝ × ℝ}
    (d : BackwardDevelopment 2 Λ (kM uIn t (t+η)) (dataM uIn t (t+η))
      centerLine (phiCenterLog c)
      (fun p => Real.exp (mixedDatum t (phiCenterLog c) XL p).2.1)
      (fun p => (mixedDatum t (phiCenterLog c) XL p).1)
      (fun p => (mixedDatum t (phiCenterLog c) XL p).2.2)) :
    let P := centreTriangle uIn s
    let N := regionIIBootXi c Λ uIn uIn s
    let T := regionI c Λ uIn ∪ (d.domain ∩ P)
    let S := d.domain ∩ N
    ∃ Q : Set (ℝ × ℝ), UniqueDiffOn ℝ Q ∧
      MapsTo (Eiib299.chartW n) Q T ∧ MapsTo (Eiib299.chartW n) Q (regionII c Λ uIn) ∧
      (∀ q ∈ Q, q.2 < 0) ∧
      MapsTo (fun p => (p.1,coordV n p.2)) S Q ∧ S ⊆ T ∧ S ⊆ regionII c Λ uIn ∧
      (∀ p ∈ S, regionIIBootXi c Λ uIn p.1 p.2 ⊆ S) := by
  intro P N T S
  have hn1 : 1 ≤ n := by omega
  have hcne := (Phia285.canonicalParameter_bounds hn hc).2.2
  have hs : s < 0 := hst.trans ht
  have hN := (riiBc_cut_natural_boundary hcne hΛ hs hcorner hstrict hcurve).2.2.1
  have hNP : N ⊆ P := by
    intro p hp
    change p ∈ regionIIBootXi c Λ uIn uIn s at hp
    rw [hN] at hp
    exact hp.2
  have hPK : P ⊆ kM uIn t (t+η) := by
    intro p hp
    exact ⟨hp.1,hp.2.1.trans (hp.2.2.trans hst.le),hp.2.1,
      (hp.2.2.trans hst.le).trans (le_add_of_nonneg_right hη.le)⟩
  have hpV : (uIn,coordV n s) ∈ regionIIV n c Λ uIn := ⟨(uIn,s),hcorner,rfl⟩
  have hle : coordV n (vCurve c Λ uIn) ≤ coordV n s :=
    ((SmallB151.regionIIV_iff hn1 c Λ uIn (uIn,coordV n s)).1 hpV).2.2.1
  have hnd : coordV n (vCurve c Λ uIn) < coordV n s := by
    apply lt_of_le_of_ne hle
    intro he
    have hh := congrArg (fun V : ℝ => -|V| ^ (2*n)) he
    rw [SmallB151.negPow_coordV hn1 (xi_vCurve_neg_of_neg hcne hΛ hcorner.2.1).le,
      SmallB151.negPow_coordV hn1 hs.le] at hh
    exact hstrict.ne hh
  let F := regionIIRect n c Λ uIn uIn (coordV n s)
  have hF := (SmallB151.regionIIRect_geometry hn hc hΛ hpV hnd).1
  have hself : (uIn,s) ∈ N := ⟨hcorner,le_rfl,
    (xi_vCurve_le_iff_le_uCurve hcne hΛ hcorner.2.1 hs).1 hstrict.le,le_rfl⟩
  have hFN : MapsTo (Eiib299.chartW n) F N :=
    Rii283.Bulk.chart_rect_mapsTo_boot hn hc hΛ hcorner hself
  obtain ⟨O,hO,hdO⟩ := d.relativeOpen
  let Q := F ∩ Eiib299.chartW n ⁻¹' O
  have hw : Continuous (Eiib299.chartW n) := by
    exact continuous_fst.prodMk ((continuous_abs.comp continuous_snd).pow _).neg
  have hQ : UniqueDiffOn ℝ Q := hF.inter (hO.preimage hw)
  have hQT : MapsTo (Eiib299.chartW n) Q T := by
    intro q hq
    have hqP := hNP (hFN hq.1)
    exact Or.inr ⟨hdO.symm ▸ ⟨hq.2,hPK hqP⟩,hqP⟩
  have hQR : MapsTo (Eiib299.chartW n) Q (regionII c Λ uIn) :=
    fun q hq => (hFN hq.1).1
  have hneg : ∀ q ∈ Q, q.2 < 0 :=
    fun q hq => ((SmallB151.regionIIV_iff hn1 c Λ uIn q).1 hq.1.1).2.2.2
  have hSQ : MapsTo (fun p => (p.1,coordV n p.2)) S Q := by
    intro p hp
    have hpV : (p.1,coordV n p.2) ∈ regionIIV n c Λ uIn := ⟨p,hp.2.1,rfl⟩
    have hpG := (SmallB151.regionIIV_iff hn1 c Λ uIn (p.1,coordV n p.2)).1 hpV
    refine ⟨⟨hpV,hp.2.2.1,?_,hpG.2.2.1,?_⟩,?_⟩
    · simpa only [SmallB151.negPow_coordV hn1 hs.le] using hp.2.2.2.1
    · apply (SmallB151.coordV_le_iff hn1 hp.2.1.2.2.2.le (SmallB151.coordV_neg hs)).2
      simpa only [SmallB151.negPow_coordV hn1 hs.le] using hp.2.2.2.2
    · change Eiib299.chartW n (p.1,coordV n p.2) ∈ O
      have he : Eiib299.chartW n (p.1,coordV n p.2) = p :=
        Prod.ext rfl (SmallB151.negPow_coordV hn1 hp.2.1.2.2.2.le)
      rw [he]
      exact (hdO ▸ hp.1).1
  have hST : S ⊆ T := fun p hp => Or.inr ⟨hp.1,hNP hp.2⟩
  have hpast : ∀ p ∈ S, regionIIBootXi c Λ uIn p.1 p.2 ⊆ S := by
    intro p hp q hq
    have hqN : q ∈ N := Rii283.Bulk.sourceBoot_subset hcne hΛ hcorner hp.2 hq
    exact ⟨d.past.2 p hp.1 q (hPK (hNP hqN)) ⟨hq.2.1,hq.2.2.2⟩,hqN⟩
  exact ⟨Q,hQ,hQT,hQR,hneg,hSQ,hST,fun p hp => hp.2.1,hpast⟩

end CriticalCollapse.RiiOwnerA
