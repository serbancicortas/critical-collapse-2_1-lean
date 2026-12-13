module

public import CriticalCollapse.Proofs.LocexJet2.Locality

@[expose] public section

namespace CriticalCollapse.LocexJet2

open Set Filter Topology LocexLean Loc4 Loc4b

/-- The physical radial domain of a general K,:
centre jets are the derivatives from the side ρ≥0. K need not itself be regular. -/
def radialDomain (K : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  (Ici 0 ×ˢ (univ : Set ℝ)) ∩ K

/-- The union of all open neighbourhoods whose physical half lies in K and
whose time coordinate lies in I, source. -/
def centreNeighbourhood (K : Set (ℝ × ℝ)) (I : Set ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ U : Set (ℝ × ℝ), IsOpen U ∧ p ∈ U ∧ halfDomain U ⊆ K ∧
    ∀ q ∈ U, q.2 ∈ I}

/-- Graph node LOCEX-JET: the union of local centre
neighbourhoods is open, without any topological regularity assumption on K. -/
theorem locexJet_centreNeighbourhood_open (K : Set (ℝ × ℝ)) (I : Set ℝ) :
    IsOpen (centreNeighbourhood K I) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro p ⟨U,hU,hp,hsub,hI⟩
  exact Filter.mem_of_superset (hU.mem_nhds hp)
    (fun q hq => ⟨U,hU,hq,hsub,hI⟩)

/-- Graph node LOCEX-JET: the locally
positive strip places the whole centre interval in the open centre neighbourhood. -/
theorem locexJet_centreNeighbourhood_mem {K : Set (ℝ × ℝ)} {I : Set ℝ}
    (hK : ContainsCentreStrip K I) {t : ℝ} (ht : t ∈ I) :
    ((0 : ℝ),t) ∈ centreNeighbourhood K I := by
  obtain ⟨ε,hε,hI,hsub⟩ := hK.local_strip t ht
  refine ⟨Iio ε ×ˢ Ioo (t-ε) (t+ε),isOpen_Iio.prod isOpen_Ioo,
    ⟨hε,by constructor <;> linarith⟩,?_,?_⟩
  · intro p hp
    exact hsub ⟨⟨hp.1.1,hp.2.1⟩,hp.2.2⟩
  · intro p hp
    exact hI hp.2

/-- Graph node LOCEX-JET: the regular relative
centre neighbourhood is contained in the original general K. -/
theorem locexJet_centreNeighbourhood_subset (K : Set (ℝ × ℝ)) (I : Set ℝ) :
    halfDomain (centreNeighbourhood K I) ⊆ K := by
  rintro p ⟨hp,U,hU,hpU,hsub,hI⟩
  exact hsub ⟨hp,hpU⟩

/-- Graph node LOCEX-JET: the chosen neighbourhood
is an open restriction of the physical radial domain. -/
theorem locexJet_radialDomain_inter (K : Set (ℝ × ℝ)) (I : Set ℝ) :
    radialDomain K ∩ centreNeighbourhood K I = halfDomain (centreNeighbourhood K I) := by
  ext p
  constructor
  · intro hp
    exact ⟨hp.1.1,hp.2⟩
  · intro hp
    exact ⟨⟨hp.1,locexJet_centreNeighbourhood_subset K I hp⟩,hp.2⟩

/-- Graph node LOCEX-JET: the general-K
hypothesis supplies all regular-domain geometry needed for the finite recursions. -/
theorem locexJet_centreDomain {K : Set (ℝ × ℝ)} {I : Set ℝ}
    (hK : ContainsCentreStrip K I) :
    JetDomain (halfDomain (centreNeighbourhood K I)) I :=
  locexJet_halfDomain (locexJet_centreNeighbourhood_open K I) hK.interval_open
    (fun _ ht => locexJet_centreNeighbourhood_mem hK ht)

/-- Graph node LOCEX-JET: the local and
physical general-K radial jets agree on the entire centre interval at every order. -/
theorem locexJet_centreDomain_jets {K : Set (ℝ × ℝ)} {I : Set ℝ}
    (hK : ContainsCentreStrip K I) (f : ℝ × ℝ → ℝ) (n : ℕ) :
    EqOn (centreJet (halfDomain (centreNeighbourhood K I)) f n)
      (centreJet (radialDomain K) f n) I := by
  intro t ht
  have hp : ((0 : ℝ),t) ∈ radialDomain K ∩ centreNeighbourhood K I := by
    rw [locexJet_radialDomain_inter]
    exact (locexJet_centreDomain hK).centre_mem t ht
  have he := locexJet_iterU_inter_open (D := radialDomain K)
    (locexJet_centreNeighbourhood_open K I) n f hp
  rw [locexJet_radialDomain_inter] at he
  exact he

end CriticalCollapse.LocexJet2
