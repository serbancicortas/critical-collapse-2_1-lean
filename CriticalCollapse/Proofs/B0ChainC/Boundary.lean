module

public import CriticalCollapse.Proofs.CovRootB.GaugeBoundary

@[expose] public section
namespace CriticalCollapse.B0ChainC
open Set

/-- Graph node B0-BDRY (BRANCH-ZERO L.563-572; SWEEP2 L.92-110):
the full boundary of the truncated triangle, its unique first centre endpoint,
its nonempty outgoing central boundary reaching the outer null edge, and the
empty remaining singular boundary. All hypotheses are the source domain shape. -/
theorem b0Bdry {rIn vStar : ℝ} {D : Set (ℝ × ℝ)}
    (hv : 0 < vStar) (hcut : vStar < 2 * rIn)
    (hD : D = domainOfDependence rIn ∩ {p | p.1 < vStar}) :
    closure D = domainOfDependence rIn ∩ {p | p.1 ≤ vStar} ∧
    closure D \ D = {vStar} ×ˢ Icc vStar (2 * rIn) ∧
    centerEndpoint D = {(vStar,vStar)} ∧
    (vStar,vStar) ≠ (2 * rIn,2 * rIn) ∧
    Geom.IsFirstSingularPoint rIn D (vStar,vStar) ∧
    D ≠ domainOfDependence rIn ∧
    centralSingularBoundary D = {vStar} ×ˢ Ioc vStar (2 * rIn) ∧
    (centralSingularBoundary D).Nonempty ∧
    (vStar,2 * rIn) ∈ centralSingularBoundary D ∧
    (vStar,2 * rIn) ∈ {p ∈ domainOfDependence rIn | p.2 = 2 * rIn} ∧
    singularBoundary rIn D = ∅ ∧
    D ∩ {p ∈ domainOfDependence rIn | p.2 = 2 * rIn} =
      Ico 0 vStar ×ˢ {2 * rIn} ∧
    closure D \ D = {(vStar,vStar)} ∪ centralSingularBoundary D := by
  obtain ⟨hne,hbd,hcentre⟩ := CovRootB.covRoot_boundaryOfGauge hv hcut hD
  obtain ⟨hfirst,hsplit,hcentral,hsingular⟩ := CovRootB.covCut0_boundaryOfGauge hv hcut hD
  have hcl : closure D = domainOfDependence rIn ∩ {p | p.1 ≤ vStar} := by
    apply Subset.antisymm
    · apply closure_minimal
      · rw [hD]
        exact fun p hp => ⟨hp.1,(show p.1 < vStar from hp.2).le⟩
      · exact (Geom.isClosed_domainOfDependence rIn).inter
          (isClosed_le continuous_fst continuous_const)
    · intro p hp
      by_cases hlt : p.1 < vStar
      · exact subset_closure (hD ▸ ⟨hp.1,hlt⟩)
      · have heq : p.1 = vStar := le_antisymm hp.2 (le_of_not_gt hlt)
        have hm : p ∈ {vStar} ×ˢ Icc vStar (2 * rIn) :=
          ⟨heq,heq ▸ hp.1.2.1,hp.1.2.2⟩
        exact (hbd.symm ▸ hm).1
  have hend : (vStar,2 * rIn) ∈ centralSingularBoundary D := by
    rw [hcentral]
    exact ⟨rfl,hcut,le_rfl⟩
  refine ⟨hcl,hbd,hcentre,?_,hfirst,hne,hcentral,⟨_,hend⟩,hend,
    ⟨⟨hv.le,hcut.le,le_rfl⟩,rfl⟩,hsingular,?_,?_⟩
  · intro he
    exact hcut.ne (congrArg Prod.fst he)
  · ext p
    simp only [hD,mem_inter_iff,mem_ofPred_eq,mem_prod,mem_Ico,mem_singleton_iff]
    change (((0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 2 * rIn) ∧ p.1 < vStar) ∧
      (0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 2 * rIn) ∧ p.2 = 2 * rIn) ↔
      (0 ≤ p.1 ∧ p.1 < vStar) ∧ p.2 = 2 * rIn
    constructor
    · intro hp
      exact ⟨⟨hp.1.1.1,hp.1.2⟩,hp.2.2⟩
    · rintro ⟨⟨h0,hu⟩,he⟩
      have hT : 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 2 * rIn :=
        ⟨h0,by rw [he]; exact hu.le.trans hcut.le,by rw [he]⟩
      exact ⟨⟨hT,hu⟩,hT,he⟩
  · rwa [← hcentral] at hsplit

end CriticalCollapse.B0ChainC
