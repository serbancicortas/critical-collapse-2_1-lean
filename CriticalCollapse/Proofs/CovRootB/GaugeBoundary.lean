module

public import CriticalCollapse.Proofs.CovRootB.Boundary
public import CriticalCollapse.Model.SingularBoundary

@[expose] public section
namespace CriticalCollapse.CovRootB
open Set

/-- Graph node COV-CUT0 (COVERING L.232–238; BRANCH-ZERO L.502–509):
the explicit gauge domain has the prescribed first centre singularity,
nonempty central outgoing boundary and empty remaining singular boundary.
These statements follow from the domain itself, with no field hypothesis. -/
theorem covCut0_boundaryOfGauge {rIn vStar : ℝ} {D : Set (ℝ × ℝ)}
    (hv : 0 < vStar) (hcut : vStar < 2 * rIn)
    (hD : D = domainOfDependence rIn ∩ {p | p.1 < vStar}) :
    Geom.IsFirstSingularPoint rIn D (vStar, vStar) ∧
    closure D \ D = {(vStar, vStar)} ∪ ({vStar} ×ˢ Ioc vStar (2 * rIn)) ∧
    centralSingularBoundary D = {vStar} ×ˢ Ioc vStar (2 * rIn) ∧
    singularBoundary rIn D = ∅ := by
  obtain ⟨_, hbd, hcentre⟩ := covRoot_boundaryOfGauge hv hcut hD
  have hb : (vStar, vStar) ∈ centerEndpoint D := by
    rw [hcentre]
    exact mem_singleton _
  have hsplit : {vStar} ×ˢ Icc vStar (2 * rIn) =
      {(vStar, vStar)} ∪ ({vStar} ×ˢ Ioc vStar (2 * rIn)) := by
    ext p
    simp only [mem_prod, mem_singleton_iff, mem_Icc, mem_union, mem_Ioc]
    constructor
    · rintro ⟨hu, hv₁, hv₂⟩
      rcases eq_or_lt_of_le hv₁ with he | he
      · exact Or.inl (Prod.ext hu he.symm)
      · exact Or.inr ⟨hu, he, hv₂⟩
    · rintro (rfl | h)
      · exact ⟨rfl, le_rfl, hcut.le⟩
      · exact ⟨h.1, h.2.1.le, h.2.2⟩
  have hcentral : centralSingularBoundary D = {vStar} ×ˢ Ioc vStar (2 * rIn) := by
    ext p
    constructor
    · rintro ⟨hp, b, hb', hu, hv'⟩
      rw [hcentre] at hb'
      rcases hb' with rfl
      have hnot : p ∉ D := by
        intro hm
        rw [hD] at hm
        have hu' : p.1 = vStar := hu
        have hm' : p.1 < vStar := hm.2
        linarith
      have hmem : p ∈ {vStar} ×ˢ Icc vStar (2 * rIn) := hbd ▸ ⟨hp, hnot⟩
      exact ⟨hu, hv', hmem.2.2⟩
    · intro hp
      have hp' : p ∈ closure D \ D := hbd ▸ ⟨hp.1, hp.2.1.le, hp.2.2⟩
      exact ⟨hp'.1, (vStar, vStar), hb, hp.1, hp.2.1⟩
  refine ⟨?_, hbd.trans hsplit, hcentral, ?_⟩
  · refine ⟨⟨⟨hv.le, le_rfl, hcut.le⟩, ?_⟩, ?_⟩
    · intro hp
      rw [hD] at hp
      exact (lt_irrefl vStar) hp.2
    · rintro p ⟨⟨hpT, hu, hv'⟩, hne⟩
      rw [hD]
      refine ⟨hpT, lt_of_le_of_ne hu ?_⟩
      intro he
      apply hne
      exact Prod.ext he (le_antisymm hv' (by
        have he' : p.1 = vStar := he
        have hle : p.1 ≤ p.2 := hpT.2.1
        change vStar ≤ p.2
        linarith))
  · apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    have hm := hp.1
    rw [hbd, hsplit] at hm
    rcases hm with he | he
    · exact hp.2.1 (he ▸ hb)
    · exact hp.2.2.1 (hcentral ▸ he)

end CriticalCollapse.CovRootB
