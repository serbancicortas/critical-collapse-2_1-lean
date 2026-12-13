module

public import CriticalCollapse.Proofs.NonColl.RelativePatches

@[expose] public section

namespace CriticalCollapse.NonColl

open Set Filter C3xK Gt36Q.Gluing BPIds2

/-- Graph node P:non-collapsing-data-definition (L.2377, VP-8):
all BN-09 geometry is derived for arbitrary relatively open backward and
future pieces containing the full common cone. In particular the future
piece may be the entire supplied development, rather than a full triangle. -/
theorem nonCollapsingData_relativeGluingGeometry
    {A a b : ℝ} {OL OR : Set (ℝ × ℝ)}
    (hAa : A < a) (hab : a < b) (hOL : IsOpen OL) (hOR : IsOpen OR)
    (hcone : ∀ v ∈ Icc a b, (a,v) ∈ OL ∩ OR) :
    Nonempty (BN09Geometry (OL ∩ centreLeftPiece A a b)
      (OR ∩ CentreExt.centreTriangle a b) a b) := by
  obtain ⟨G⟩ := bn09_triangular_geometry hAa hab
  let DL := OL ∩ centreLeftPiece A a b
  let DR := OR ∩ CentreExt.centreTriangle a b
  have hinterface : DL ∩ DR = {p : ℝ × ℝ | p.1 = a ∧ p.2 ∈ Icc a b} := by
    ext p
    constructor
    · intro hp
      have hh : p ∈ centreLeftPiece A a b ∩ CentreExt.centreTriangle a b :=
        ⟨hp.1.2,hp.2.2⟩
      rwa [G.outgoing.interface] at hh
    · rintro ⟨hu,hv⟩
      have hh : p ∈ centreLeftPiece A a b ∩ CentreExt.centreTriangle a b := by
        rw [G.outgoing.interface]
        exact ⟨hu,hv⟩
      have hpO : p ∈ OL ∩ OR := by
        have heq : p = (a,p.2) := Prod.ext hu rfl
        rw [heq]
        exact hcone p.2 hv
      exact ⟨⟨hpO.1,hh.1⟩,hpO.2,hh.2⟩
  have hL : DL ⊆ {p : ℝ × ℝ | p.1 ≤ a} := fun _ hp => hp.2.2
  have hR : DR ⊆ {p : ℝ × ℝ | a ≤ p.1} := fun _ hp => hp.2.1
  have hclosedL : closure DL ∩ (DL ∪ DR) ⊆ DL := by
    rintro p ⟨hp,hpL | hpR⟩
    · exact hpL
    · have hpa : p.1 ≤ a := closure_minimal hL
        (isClosed_le continuous_fst continuous_const) hp
      have he : p.1 = a := le_antisymm hpa hpR.2.1
      have hv : p.2 ∈ Icc a b := ⟨hpR.2.1.trans hpR.2.2.1,hpR.2.2.2⟩
      have hh : p ∈ DL ∩ DR := by rw [hinterface]; exact ⟨he,hv⟩
      exact hh.1
  have hclosedR : closure DR ∩ (DL ∪ DR) ⊆ DR := by
    rintro p ⟨hp,hpL | hpR⟩
    · have hpa : a ≤ p.1 := closure_minimal hR
        (isClosed_le continuous_const continuous_fst) hp
      have he : p.1 = a := le_antisymm hpL.2.2 hpa
      have hv : p.2 ∈ Icc a b := ⟨by rw [← he]; exact hpL.2.1.2.1,hpL.2.1.2.2⟩
      have hh : p ∈ DL ∩ DR := by rw [hinterface]; exact ⟨he,hv⟩
      exact hh.2
    · exact hpR
  have hsegmentsL : HasCentreSegments DL := by
    intro t ht
    have htA : (t,t) ∈ OL ∩ CentreExt.centreTriangle A a :=
      ⟨ht.1,ht.2.1.1,le_rfl,ht.2.2⟩
    have hmap : ∀ s, (s,s) ∈ OL ∩ CentreExt.centreTriangle A a → (s,s) ∈ DL := by
      intro s hs
      exact ⟨hs.1,⟨hs.2.1,le_rfl,hs.2.2.2.trans hab.le⟩,hs.2.2.2⟩
    obtain ⟨δ,hδ,hforward | hback⟩ :=
      gt04_segments_inter_centreTriangle hAa hOL t htA
    · exact ⟨δ,hδ,Or.inl (fun s hs => hmap _ (hforward s hs))⟩
    · exact ⟨δ,hδ,Or.inr (fun s hs => hmap _ (hback s hs))⟩
  refine ⟨⟨⟨hab,hL,hR,hinterface,hclosedL,hclosedR,?_,?_⟩,
    (fun _ hp => hp.2.1.2.1),(fun _ hp => hp.2.2.1),
    hsegmentsL,gt04_segments_inter_centreTriangle hab hOR,
    nonCollapsingData_relativeDense G.denseL hOL,
    nonCollapsingData_relativeDense G.denseR hOR⟩⟩
  · intro v hv
    exact nonCollapsingData_relativeRectPatch hAa hv hOL hOR
      (hcone v ⟨hv.1.le,hv.2.le⟩)
  · intro p hp
    have hh : p.1 = a ∧ p.2 ∈ Icc a b := by
      have hp' : p ∈ DL ∩ DR := hp
      rw [hinterface] at hp'
      exact hp'
    have he : p = (a,p.2) := Prod.ext hh.1 rfl
    rw [he]
    exact nonCollapsingData_relativeClosedPatch hAa hab hh.2 hOL hOR (hcone p.2 hh.2)

end CriticalCollapse.NonColl
