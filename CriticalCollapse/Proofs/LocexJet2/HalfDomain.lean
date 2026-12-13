module

public import CriticalCollapse.Proofs.LocexJet2.DomainRadius

@[expose] public section

namespace CriticalCollapse.LocexJet2

open Set Filter Topology LocexLean Loc4 Loc4b

/-- The relative half-domain in an open neighbourhood U, as used in
. The first coordinate is the nonnegative radial coordinate. -/
def halfDomain (U : Set (ℝ × ℝ)) : Set (ℝ × ℝ) := (Ici 0 ×ˢ (univ : Set ℝ)) ∩ U

/-- Graph node LOCEX-JET: the regular geometry
required by the general Leibniz proofs holds on every open local half-domain. -/
theorem locexJet_halfDomain {U : Set (ℝ × ℝ)} {I : Set ℝ}
    (hU : IsOpen U) (hI : IsOpen I)
    (hc : ∀ t ∈ I, ((0 : ℝ),t) ∈ U) : JetDomain (halfDomain U) I := by
  have hH : UniqueDiffOn ℝ (Ici (0 : ℝ) ×ˢ (univ : Set ℝ)) :=
    (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ
  refine ⟨hH.inter hU, ?_, ?_, hI.uniqueDiffOn, ?_⟩
  · intro p hp
    have hcl : p ∈ closure (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := by
      simpa only [closure_prod_eq, closure_Ioi, closure_univ] using hp.1
    apply closure_mono _ (hU.closure_inter ⟨hcl, hp.2⟩)
    apply interior_maximal _ ((isOpen_Ioi.prod isOpen_univ).inter hU)
    rintro q ⟨hq,hqU⟩
    exact ⟨⟨le_of_lt hq.1,hq.2⟩,hqU⟩
  · intro p hp
    have hpH : p ∈ interior (Ici (0 : ℝ) ×ˢ (univ : Set ℝ)) :=
      interior_mono inter_subset_left hp
    simpa only [interior_prod_eq, interior_Ici, interior_univ, mem_prod, mem_Ioi,
      mem_univ, and_true] using hpH
  · intro t ht
    exact ⟨⟨le_rfl, mem_univ t⟩,hc t ht⟩

/-- A source general-K geometry, and L.384. The width
is positive locally uniformly on the open centre interval; no regularity of K is imposed. -/
structure ContainsCentreStrip (K : Set (ℝ × ℝ)) (I : Set ℝ) : Prop where
  interval_open : IsOpen I
  local_strip : ∀ t ∈ I, ∃ ε : ℝ, 0 < ε ∧ Ioo (t-ε) (t+ε) ⊆ I ∧
    Ico (0 : ℝ) ε ×ˢ Ioo (t-ε) (t+ε) ⊆ K

/-- Graph node LOCEX-JET: every point of a
source general-K centre interval has a regular half-domain contained in K. -/
theorem locexJet_local_halfDomain {K : Set (ℝ × ℝ)} {I : Set ℝ}
    (hK : ContainsCentreStrip K I) {t : ℝ} (ht : t ∈ I) :
    ∃ ε : ℝ, 0 < ε ∧ Ioo (t-ε) (t+ε) ⊆ I ∧
      halfDomain (Iio ε ×ˢ Ioo (t-ε) (t+ε)) ⊆ K ∧
      JetDomain (halfDomain (Iio ε ×ˢ Ioo (t-ε) (t+ε))) (Ioo (t-ε) (t+ε)) := by
  obtain ⟨ε,hε,hI,hsub⟩ := hK.local_strip t ht
  refine ⟨ε,hε,hI,?_,?_⟩
  · intro p hp
    exact hsub ⟨⟨hp.1.1,hp.2.1⟩,hp.2.2⟩
  · exact locexJet_halfDomain (isOpen_Iio.prod isOpen_Ioo) isOpen_Ioo
      (fun s hs => ⟨hε,hs⟩)

end CriticalCollapse.LocexJet2
