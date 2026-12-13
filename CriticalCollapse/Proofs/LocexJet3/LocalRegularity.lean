module

public import CriticalCollapse.Proofs.LocexJet2.SmoothBridge
public import CriticalCollapse.Proofs.LocexJet2.LowJets
public import CriticalCollapse.Proofs.LocexJet2.StripGeometry
public import CriticalCollapse.Proofs.LocexJet2.Multinomial
public import CriticalCollapse.Proofs.LocexJet2.Endpoints

@[expose] public section

namespace CriticalCollapse.LocexJet3

open Set Filter Topology LocexLean LocexJet2 Loc4 Loc4b
open scoped ContDiff

/-- Classical local regularity up to the centre,:
at each centre time some physical half-box carries within-domain C^n regularity.
The box need not include any other point of K. -/
def CentreRegularity (K : Set (ℝ × ℝ)) (I : Set ℝ)
    (f : ℝ × ℝ → ℝ) (n : ℕ∞) : Prop :=
  ∀ t ∈ I, ∃ h : ℝ, 0 < h ∧
    radialDomain (Iio h ×ˢ Ioo (t-h) (t+h)) ⊆ radialDomain K ∧
    ContDiffOn ℝ n f (radialDomain (Iio h ×ˢ Ioo (t-h) (t+h)))

/-- Graph node LOCEX-JET: local half-box regularity
assembles on an open centre neighbourhood, without regularity on the rest of K. -/
theorem locexJet_regular_neighbourhood {K : Set (ℝ × ℝ)} {I : Set ℝ}
    {f : ℝ × ℝ → ℝ} {n : ℕ∞} (hf : CentreRegularity K I f n) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ (∀ t ∈ I, (0,t) ∈ U) ∧
      halfDomain U ⊆ radialDomain K ∧ ContDiffOn ℝ n f (halfDomain U) := by
  let U : Set (ℝ × ℝ) := {p | ∃ V : Set (ℝ × ℝ), IsOpen V ∧ p ∈ V ∧
    halfDomain V ⊆ radialDomain K ∧ ContDiffOn ℝ n f (halfDomain V)}
  have hU : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    rintro p ⟨V,hV,hp,hs,hr⟩
    exact Filter.mem_of_superset (hV.mem_nhds hp) (fun q hq => ⟨V,hV,hq,hs,hr⟩)
  refine ⟨U,hU,?_,?_,?_⟩
  · intro t ht
    obtain ⟨h,hh,hs,hr⟩ := hf t ht
    exact ⟨Iio h ×ˢ Ioo (t-h) (t+h),isOpen_Iio.prod isOpen_Ioo,
      ⟨hh,by constructor <;> linarith⟩,hs,hr⟩
  · rintro p ⟨hp,V,hV,hpV,hs,hr⟩
    exact hs ⟨hp,hpV⟩
  · rintro p ⟨hp,V,hV,hpV,hs,hr⟩
    have hn : ContDiffWithinAt ℝ n f (halfDomain U ∩ V) p :=
      (hr p ⟨hp,hpV⟩).mono (fun q hq => ⟨hq.1.1,hq.2⟩)
    exact (contDiffWithinAt_inter (hV.mem_nhds hpV)).mp hn

/-- Graph node LOCEX-JET: independent regularity
premises can be localized to one common physical centre neighbourhood. -/
theorem locexJet_regular_pair {K : Set (ℝ × ℝ)} {I : Set ℝ}
    {f g : ℝ × ℝ → ℝ} {n m : ℕ∞}
    (hf : CentreRegularity K I f n) (hg : CentreRegularity K I g m) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ (∀ t ∈ I, (0,t) ∈ U) ∧
      halfDomain U ⊆ radialDomain K ∧ ContDiffOn ℝ n f (halfDomain U) ∧
      ContDiffOn ℝ m g (halfDomain U) := by
  obtain ⟨U,hU,hcU,hsU,hfU⟩ := locexJet_regular_neighbourhood hf
  obtain ⟨V,hV,hcV,hsV,hgV⟩ := locexJet_regular_neighbourhood hg
  refine ⟨U ∩ V,hU.inter hV,fun t ht => ⟨hcU t ht,hcV t ht⟩,
    fun p hp => hsU ⟨hp.1,hp.2.1⟩,
    hfU.mono (fun p hp => ⟨hp.1,hp.2.1⟩),
    hgV.mono (fun p hp => ⟨hp.1,hp.2.2⟩)⟩

/-- Graph node LOCEX-JET: physical half-domains
in K are relatively open restrictions of the source derivative domain. -/
theorem locexJet_physical_inter {K U : Set (ℝ × ℝ)}
    (hs : halfDomain U ⊆ radialDomain K) : radialDomain K ∩ U = halfDomain U := by
  ext p
  constructor
  · exact fun hp => ⟨hp.1.1,hp.2⟩
  · exact fun hp => ⟨hs hp,hp.2⟩

/-- Graph node LOCEX-JET: every radial centre jet
is preserved by physical open localization, with no regularity premise. -/
theorem locexJet_physical_jets {K U : Set (ℝ × ℝ)} {I : Set ℝ}
    (hU : IsOpen U) (hc : ∀ t ∈ I, (0,t) ∈ U)
    (hs : halfDomain U ⊆ radialDomain K) (f : ℝ × ℝ → ℝ) (n : ℕ) :
    EqOn (centreJet (halfDomain U) f n) (centreJet (radialDomain K) f n) I := by
  intro t ht
  have hp : (0,t) ∈ halfDomain U := ⟨⟨le_rfl,mem_univ _⟩,hc t ht⟩
  have he := locexJet_iterU_inter_open (D := radialDomain K) hU n f
  rw [locexJet_physical_inter hs] at he
  exact he hp

/-- Graph node LOCEX-JET: the source
equations and centre data transfer to a physical open restriction without
assuming regularity on all of K, even for the fields absent from a recursion. -/
theorem locexJet_physical_equations {K U : Set (ℝ × ℝ)} {I : Set ℝ}
    (hU : IsOpen U) (hc : ∀ t ∈ I, (0,t) ∈ U)
    (hs : halfDomain U ⊆ radialDomain K) {Λ : ℝ}
    {r W φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (h : CentreJetEquations (radialDomain K) I Λ r W φ F) :
    CentreJetEquations (halfDomain U) I Λ r W φ F := by
  have he := locexJet_physical_inter hs
  have h1 := fun e f => locexJet_dirD_inter_open (D := radialDomain K) hU e f
  have h2 := fun e v f => locexJet_two_inter_open (D := radialDomain K) hU e v f
  rw [he] at h1 h2
  refine ⟨fun p hp => h.lapse_positive p (hs hp),?_,?_,?_,?_⟩
  · intro p hp hρ
    simpa only [partialU_eq_dirD,partialV_eq_dirD,h2 _ _ _ hp] using
      h.radius_wave p (hs hp) hρ
  · intro p hp hρ
    simpa only [partialU_eq_dirD,partialV_eq_dirD,h2 _ _ _ hp,h1 _ _ hp] using
      h.scalar_wave p (hs hp) hρ
  · intro p hp hρ
    simpa only [partialU_eq_dirD,partialV_eq_dirD,h2 _ _ _ hp,h1 _ _ hp] using
      h.lapse_wave p (hs hp) hρ
  · intro t ht
    have hp : (0,t) ∈ halfDomain U := ⟨⟨le_rfl,mem_univ _⟩,hc t ht⟩
    simpa only [partialU_eq_dirD,h1 _ _ hp] using h.centre_data t ht

end CriticalCollapse.LocexJet3
