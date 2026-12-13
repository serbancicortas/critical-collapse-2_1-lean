module

public import CriticalCollapse.Proofs.NonColl.RealTriangle
public import CriticalCollapse.Proofs.RiiOwnerA.ContinuationChart

@[expose] public section

namespace CriticalCollapse.NonColl

open Set DoubleNull Geom LocRi191 Gcc258 CentreExt Riixi300 RiiOwnerA RiiX2

/-- The real outgoing chart of the relatively open compact development
has unique within-domain derivatives and contains every source past. -/
theorem l94Audit_realCutChart {c Λ uIn s t η : ℝ}
    (hc : 3 / 4 ≤ c ^ 2) (hc1 : c ^ 2 < 1) (hΛ : Λ < 0)
    (hst : s < t) (ht : t < 0) (hη : 0 < η)
    (hcorner : (uIn,s) ∈ regionII c Λ uIn) (hstrict : vCurve c Λ uIn < s)
    (hcurve : ∀ u ∈ Ico uIn 0, u < vCurve c Λ u)
    {XL : ℝ → ℝ × ℝ × ℝ}
    (d : BackwardDevelopment 2 Λ (kM uIn t (t+η)) (dataM uIn t (t+η))
      centerLine (phiCenterLog c)
      (fun p => Real.exp (mixedDatum t (phiCenterLog c) XL p).2.1)
      (fun p => (mixedDatum t (phiCenterLog c) XL p).1)
      (fun p => (mixedDatum t (phiCenterLog c) XL p).2.2)) :
    let m := 1 / (2 * (1 - c ^ 2))
    let w := fun q : ℝ × ℝ => (q.1,inverseVChart m q.2)
    let chart := fun p : ℝ × ℝ => (p.1,l94VChart m p.2)
    let P := centreTriangle uIn s
    let N := regionIIBootXi c Λ uIn uIn s
    let T := regionI c Λ uIn ∪ (d.domain ∩ P)
    let S := d.domain ∩ N
    ∃ Q : Set (ℝ × ℝ), UniqueDiffOn ℝ Q ∧
      MapsTo w Q T ∧ MapsTo w Q (regionII c Λ uIn) ∧ (∀ q ∈ Q, q.2 < 0) ∧
      MapsTo chart S Q ∧ S ⊆ T ∧ S ⊆ regionII c Λ uIn ∧
      (∀ p ∈ S, regionIIBootXi c Λ uIn p.1 p.2 ⊆ S) := by
  intro m w chart P N T S
  have hcne : c ≠ 0 := by
    intro he
    norm_num [he] at hc
  have hs : s < 0 := hst.trans ht
  have hm : 0 < m := by dsimp [m]; positivity
  let χ := l94Audit_realChartDiffeomorphism hm 1
  have hN := (riiBc_cut_natural_boundary hcne hΛ hs hcorner hstrict hcurve).2.2.1
  change N = regionII c Λ uIn ∩ P at hN
  have hNP : N ⊆ P := fun p hp => (hN ▸ hp).2
  have hPK : P ⊆ kM uIn t (t+η) := by
    intro p hp
    exact ⟨hp.1,hp.2.1.trans (hp.2.2.trans hst.le),hp.2.1,
      (hp.2.2.trans hst.le).trans (le_add_of_nonneg_right hη.le)⟩
  let F := chart '' N
  have hF : UniqueDiffOn ℝ F := by
    dsimp only [F,N]
    change UniqueDiffOn ℝ (chart '' {p | p ∈ regionII c Λ uIn ∧
      uIn ≤ p.1 ∧ p.1 ≤ uCurve c Λ s ∧ p.2 ≤ s})
    rw [← Rii283.regionIIUVRect_eq_sourceSet]
    exact (l94Audit_realTriangle hc hc1 hΛ hcorner).2.2.2.2.2
      (χ.strictMonoOn (xi_vCurve_neg_of_neg hcne hΛ hcorner.2.1) hs hstrict)
  obtain ⟨O,hO,hdO⟩ := d.relativeOpen
  let Q := F ∩ w ⁻¹' O
  have hw : Continuous w := by
    apply continuous_fst.prodMk
    exact ((continuous_abs.comp continuous_snd).rpow_const
      (fun _ => Or.inr (by positivity : 0 ≤ 2 * m))).neg
  have hQ : UniqueDiffOn ℝ Q := hF.inter (hO.preimage hw)
  have hleft (p : ℝ × ℝ) (hp : p ∈ N) : w (chart p) = p :=
    Prod.ext rfl (χ.leftInvOn hp.1.2.2.2)
  have hFN : MapsTo w F N := by
    rintro q ⟨p,hp,rfl⟩
    rwa [hleft p hp]
  have hQT : MapsTo w Q T := by
    intro q hq
    have hqP := hNP (hFN hq.1)
    exact Or.inr ⟨hdO.symm ▸ ⟨hq.2,hPK hqP⟩,hqP⟩
  have hQR : MapsTo w Q (regionII c Λ uIn) := fun q hq => (hFN hq.1).1
  have hneg : ∀ q ∈ Q, q.2 < 0 := by
    rintro q ⟨⟨p,hp,rfl⟩,_⟩
    exact χ.mapsTo hp.1.2.2.2
  have hSQ : MapsTo chart S Q := by
    intro p hp
    refine ⟨⟨p,hp.2,rfl⟩,?_⟩
    change w (chart p) ∈ O
    rw [hleft p hp.2]
    exact (hdO ▸ hp.1).1
  have hpast : ∀ p ∈ S, regionIIBootXi c Λ uIn p.1 p.2 ⊆ S := by
    intro p hp q hq
    have hqN : q ∈ N := Rii283.Bulk.sourceBoot_subset hcne hΛ hcorner hp.2 hq
    exact ⟨d.past.2 p hp.1 q (hPK (hNP hqN)) ⟨hq.2.1,hq.2.2.2⟩,hqN⟩
  exact ⟨Q,hQ,hQT,hQR,hneg,hSQ,fun p hp => Or.inr ⟨hp.1,hNP hp.2⟩,fun p hp => hp.2.1,hpast⟩

end CriticalCollapse.NonColl
