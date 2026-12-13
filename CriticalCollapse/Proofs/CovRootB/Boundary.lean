module

public import CriticalCollapse.Proofs.CovRootB.GeometryAssembly
public import CriticalCollapse.Proofs.Geom.FirstSingular

@[expose] public section
namespace CriticalCollapse.CovRootB
open Set

/-- Graph nodes COV-ROOT#locally-naked and COV-ROOT#centre-profile
(COVERING L.158–168, L.342–345): the explicit gauge domain determines its
entire missing outgoing segment and its unique centre endpoint. -/
theorem covRoot_boundaryOfGauge {rIn vStar : ℝ} {D : Set (ℝ × ℝ)}
    (hv : 0 < vStar) (hcut : vStar < 2 * rIn)
    (hD : D = domainOfDependence rIn ∩ {p | p.1 < vStar}) :
    D ≠ domainOfDependence rIn ∧
    closure D \ D = {vStar} ×ˢ Icc vStar (2 * rIn) ∧
    centerEndpoint D = {(vStar, vStar)} := by
  have htop : vStar ∈ closure (Ico 0 vStar) := by
    rw [closure_Ico hv.ne]
    exact ⟨hv.le, le_rfl⟩
  have hclosed : closure D ⊆ domainOfDependence rIn ∩ {p | p.1 ≤ vStar} := by
    apply closure_minimal
    · rw [hD]
      intro p hp
      refine ⟨hp.1, ?_⟩
      change p.1 ≤ vStar
      exact (show p.1 < vStar from hp.2).le
    · exact (Geom.isClosed_domainOfDependence rIn).inter
        (isClosed_le continuous_fst continuous_const)
  have hsegment : ∀ v ∈ Icc vStar (2 * rIn), (vStar, v) ∈ closure D := by
    intro v hv'
    have hm : (fun x : ℝ => (x, v)) '' Ico 0 vStar ⊆ D := by
      rintro p ⟨x, hx, rfl⟩
      rw [hD]
      exact ⟨⟨hx.1, hx.2.le.trans hv'.1, hv'.2⟩, hx.2⟩
    exact closure_mono hm
      (image_closure_subset_closure_image (continuous_id.prodMk continuous_const)
        (mem_image_of_mem _ htop))
  have hbd : closure D \ D = {vStar} ×ˢ Icc vStar (2 * rIn) := by
    ext p
    constructor
    · intro hp
      have hpc := hclosed hp.1
      have hpeq : p.1 = vStar := by
        by_contra he
        exact hp.2 (hD ▸ ⟨hpc.1, lt_of_le_of_ne hpc.2 he⟩)
      exact ⟨hpeq, hpeq ▸ hpc.1.2.1, hpc.1.2.2⟩
    · intro hp
      have hpeq : p.1 = vStar := hp.1
      have hp' : p = (vStar, p.2) := Prod.ext hpeq rfl
      refine ⟨hp' ▸ hsegment p.2 hp.2, ?_⟩
      rw [hD]
      intro hmem
      exact (lt_irrefl vStar) (hpeq ▸ hmem.2)
  have hepoint : (vStar, vStar) ∈ centerEndpoint D := by
    have hm : (fun x : ℝ => (x, x)) '' Ico 0 vStar ⊆ D ∩ centerLine := by
      rintro p ⟨x, hx, rfl⟩
      refine ⟨?_, rfl⟩
      rw [hD]
      exact ⟨⟨hx.1, le_rfl, hx.2.le.trans hcut.le⟩, hx.2⟩
    refine ⟨closure_mono hm
      (image_closure_subset_closure_image (continuous_id.prodMk continuous_id)
        (mem_image_of_mem _ htop)), ?_⟩
    intro hp
    have := hp.1
    rw [hD] at this
    exact (lt_irrefl vStar) this.2
  refine ⟨?_, hbd, ?_⟩
  · intro he
    have hm : (vStar, vStar) ∈ D := he ▸ ⟨hv.le, le_rfl, hcut.le⟩
    rw [hD] at hm
    exact (lt_irrefl vStar) hm.2
  · ext p
    constructor
    · intro hp
      have hline : p ∈ centerLine :=
        closure_minimal inter_subset_right
          (isClosed_eq continuous_fst continuous_snd) hp.1
      have hnot : p ∉ D := fun hm => hp.2 ⟨hm, hline⟩
      have hmem : p ∈ closure D \ D :=
        ⟨closure_mono inter_subset_left hp.1, hnot⟩
      rw [hbd] at hmem
      exact Prod.ext hmem.1 (hline.symm.trans hmem.1)
    · rintro rfl
      exact hepoint

end CriticalCollapse.CovRootB
