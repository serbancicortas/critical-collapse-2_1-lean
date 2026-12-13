module

public import CriticalCollapse.Proofs.GtCore148.GT19
public import CriticalCollapse.Proofs.CextO.Locality
public import CriticalCollapse.Model.IsMaximalDevelopment

@[expose] public section
namespace CriticalCollapse.GtChain176
open Set Filter Topology

/--: a member of the set of all developments
of fixed data and fixed classical order. The fields use the frozen carrier. -/
structure Development (k : ℕ) (Λ rIn : ℝ) (φd : ℝ → ℝ) where
  domain : Set (ℝ × ℝ)
  lapse : ℝ × ℝ → ℝ
  radius : ℝ × ℝ → ℝ
  scalar : ℝ × ℝ → ℝ
  valid : IsDevelopment k Λ rIn φd domain lapse radius scalar

variable {k : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ}

/--: D* is the union of all development domains. -/
def unionDomain (k : ℕ) (Λ rIn : ℝ) (φd : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ d : Development k Λ rIn φd, p ∈ d.domain}

/--: choose the fields of a development through p;
GT-19 makes their values independent of that choice on D*. -/
noncomputable def unionFields (k : ℕ) (Λ rIn : ℝ) (φd : ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ × ℝ × ℝ := by
  classical
  exact if hp : p ∈ unionDomain k Λ rIn φd then
    let d := Classical.choose hp
    (d.lapse p, d.radius p, d.scalar p)
  else (0,0,0)

/-- Graph node GT-21: the union fields agree
with every original development on its entire domain. -/
theorem gt21_unionFields_eq (d : Development k Λ rIn φd) {p : ℝ × ℝ}
    (hp : p ∈ d.domain) :
    unionFields k Λ rIn φd p = (d.lapse p,d.radius p,d.scalar p) := by
  classical
  have hpU : p ∈ unionDomain k Λ rIn φd := ⟨d,hp⟩
  simp only [unionFields, dite_eq_left hpU]
  have he := GtCore148.gt19_sameData (Classical.choose hpU).valid d.valid
    ⟨Classical.choose_spec hpU,hp⟩
  simp only [GtMisc.fieldTuple, Prod.mk.injEq] at he ⊢
  exact ⟨he.2.1,he.1,he.2.2⟩

/-- Graph node GT-21: every development is
contained in D*, which is contained in the fixed model triangle. -/
theorem gt21_unionDomain_subset : unionDomain k Λ rIn φd ⊆ domainOfDependence rIn := by
  rintro p ⟨d,hp⟩
  exact d.valid.2.1 hp

/-- Graph node GT-21: D* is relatively open. -/
theorem gt21_unionDomain_open : ∃ U : Set (ℝ × ℝ), IsOpen U ∧
    unionDomain k Λ rIn φd = U ∩ domainOfDependence rIn := by
  classical
  let O := fun d : Development k Λ rIn φd => Classical.choose d.valid.2.2.1
  have hO (d : Development k Λ rIn φd) : IsOpen (O d) ∧
      d.domain = O d ∩ domainOfDependence rIn := Classical.choose_spec d.valid.2.2.1
  refine ⟨⋃ d, O d,isOpen_iUnion (fun d => (hO d).1),?_⟩
  ext p
  constructor
  · rintro ⟨d,hp⟩
    rw [(hO d).2] at hp
    exact ⟨mem_iUnion.mpr ⟨d,hp.1⟩,hp.2⟩
  · rintro ⟨hp,hT⟩
    obtain ⟨d,hd⟩ := mem_iUnion.mp hp
    exact ⟨d,(hO d).2 ▸ ⟨hd,hT⟩⟩

/-- Graph node GT-21: near each point of
an original development, its domain and D* have the same germ. -/
theorem gt21_domain_germ (d : Development k Λ rIn φd) {p : ℝ × ℝ}
    (hp : p ∈ d.domain) : d.domain =ᶠ[𝓝 p] unionDomain k Λ rIn φd := by
  obtain ⟨O,hO,hd⟩ := d.valid.2.2.1
  have hpO : p ∈ O := (hd ▸ hp).1
  apply CextO.set_germ_of_mem_nhdsWithin (E := unionDomain k Λ rIn φd)
    (fun q hq => ⟨d,hq⟩)
  apply mem_of_superset (inter_mem_nhdsWithin _ (hO.mem_nhds hpO))
  rintro q ⟨hqU,hqO⟩
  rw [hd]
  exact ⟨hqO,gt21_unionDomain_subset hqU⟩

/-- Graph node GT-21: classical within-domain
regularity passes to D* from its locally agreeing development fields. -/
theorem gt21_contDiff_union {n : WithTop ℕ∞} {f : ℝ × ℝ → ℝ}
    (fd : Development k Λ rIn φd → (ℝ × ℝ → ℝ))
    (hc : ∀ d, ContDiffOn ℝ n (fd d) d.domain)
    (he : ∀ d, EqOn f (fd d) d.domain) :
    ContDiffOn ℝ n f (unionDomain k Λ rIn φd) := by
  rintro p ⟨d,hp⟩
  have h := (hc d p hp).congr_of_mem (he d) hp
  exact h.congr_set (gt21_domain_germ d hp)

/-- Graph node GT-21: componentwise agreement
of the well-defined union fields with each development. -/
theorem gt21_union_components (d : Development k Λ rIn φd) :
    EqOn (fun p => (unionFields k Λ rIn φd p).1) d.lapse d.domain ∧
    EqOn (fun p => (unionFields k Λ rIn φd p).2.1) d.radius d.domain ∧
    EqOn (fun p => (unionFields k Λ rIn φd p).2.2) d.scalar d.domain := by
  exact ⟨fun p hp => congrArg Prod.fst (gt21_unionFields_eq d hp),
    fun p hp => congrArg (fun x => x.2.1) (gt21_unionFields_eq d hp),
    fun p hp => congrArg (fun x => x.2.2) (gt21_unionFields_eq d hp)⟩

/-- Graph node GT-21: the fields on the
union satisfy the frozen development predicate, including the equations,
within-domain regularity and the centre mass condition. -/
theorem gt21_union_isDevelopment (d₀ : Development k Λ rIn φd) :
    IsDevelopment k Λ rIn φd (unionDomain k Λ rIn φd)
      (fun p => (unionFields k Λ rIn φd p).1)
      (fun p => (unionFields k Λ rIn φd p).2.1)
      (fun p => (unionFields k Λ rIn φd p).2.2) := by
  have hfields (d : Development k Λ rIn φd) {p : ℝ × ℝ} (hp : p ∈ d.domain) :
      d.lapse =ᶠ[𝓝[d.domain] p] (fun q => (unionFields k Λ rIn φd q).1) ∧
      d.radius =ᶠ[𝓝[d.domain] p] (fun q => (unionFields k Λ rIn φd q).2.1) ∧
      d.scalar =ᶠ[𝓝[d.domain] p] (fun q => (unionFields k Λ rIn φd q).2.2) := by
    have he := gt21_union_components d
    exact ⟨Filter.eventually_of_mem self_mem_nhdsWithin (fun q hq => (he.1 hq).symm),
      Filter.eventually_of_mem self_mem_nhdsWithin (fun q hq => (he.2.1 hq).symm),
      Filter.eventually_of_mem self_mem_nhdsWithin (fun q hq => (he.2.2 hq).symm)⟩
  refine ⟨d₀.valid.1,gt21_unionDomain_subset,gt21_unionDomain_open,?_,?_,?_,?_,?_,?_⟩
  · rintro p ⟨d,hp⟩ q hq hu hv
    exact ⟨d,d.valid.2.2.2.1 p hp q hq hu hv⟩
  · intro p hp
    exact ⟨d₀,d₀.valid.2.2.2.2.1 hp⟩
  · apply Model2.pDoubleNullSystem_iff.mpr
    refine ⟨d₀.valid.2.2.2.2.2.1.1,?_,?_,?_,?_,?_,?_⟩
    · rintro p ⟨d,hp⟩
      exact (d.valid.2.2.2.2.2.1.2.1 p hp).mono (fun q hq => ⟨d,hq⟩)
    · exact gt21_contDiff_union Development.lapse
        (fun d => d.valid.2.2.2.2.2.1.2.2.1) (fun d => (gt21_union_components d).1)
    · exact gt21_contDiff_union Development.radius
        (fun d => d.valid.2.2.2.2.2.1.2.2.2.1) (fun d => (gt21_union_components d).2.1)
    · exact gt21_contDiff_union Development.scalar
        (fun d => d.valid.2.2.2.2.2.1.2.2.2.2.1) (fun d => (gt21_union_components d).2.2)
    · rintro p ⟨d,hp⟩
      exact lt_of_lt_of_eq (d.valid.2.2.2.2.2.1.2.2.2.2.2.1 p hp)
        ((gt21_union_components d).1 hp).symm
    · rintro p ⟨d,hp⟩
      have he := gt21_union_components d
      have hg := hfields d hp
      exact CextO.doubleNullSystemAt_germ (gt21_domain_germ d hp)
        hg.1 hg.2.1 hg.2.2 (he.1 hp).symm (he.2.1 hp).symm (he.2.2 hp).symm
        ((Model2.pDoubleNullSystem_iff.mp d.valid.2.2.2.2.2.1).2.2.2.2.2.2 p hp)
  · rintro p ⟨d,hp⟩
    rw [(gt21_union_components d).2.1 hp]
    exact d.valid.2.2.2.2.2.2.1 p hp
  · rintro p ⟨d,hp⟩ hc
    have he := gt21_union_components d
    rw [← CextO.hawkingMass_germ_eq (gt21_domain_germ d hp)
      (he.1 hp).symm (hfields d hp).2.1 (he.2.1 hp).symm]
    exact d.valid.2.2.2.2.2.2.2.1 p hp hc
  · intro p hp
    have he := gt21_union_components d₀
    rw [he.2.1 (d₀.valid.2.2.2.2.1 hp),he.2.2 (d₀.valid.2.2.2.2.1 hp)]
    exact d₀.valid.2.2.2.2.2.2.2.2 p hp

/-- Graph node GT-21: D* carries a
development, is the unique maximal development, and contains and agrees
with every development. The only premise is existence of one development. -/
theorem gt21
    (hex : ∃ (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      IsDevelopment k Λ rIn φd D Ω r φ) :
    IsDevelopment k Λ rIn φd (unionDomain k Λ rIn φd)
      (fun p => (unionFields k Λ rIn φd p).1)
      (fun p => (unionFields k Λ rIn φd p).2.1)
      (fun p => (unionFields k Λ rIn φd p).2.2) ∧
    (IsMaximalDevelopment k Λ rIn φd (unionDomain k Λ rIn φd)
      (fun p => (unionFields k Λ rIn φd p).1)
      (fun p => (unionFields k Λ rIn φd p).2.1)
      (fun p => (unionFields k Λ rIn φd p).2.2) ∧
      ∀ (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
        IsMaximalDevelopment k Λ rIn φd D Ω r φ →
        D = unionDomain k Λ rIn φd ∧
        EqOn Ω (fun p => (unionFields k Λ rIn φd p).1) D ∧
        EqOn r (fun p => (unionFields k Λ rIn φd p).2.1) D ∧
        EqOn φ (fun p => (unionFields k Λ rIn φd p).2.2) D) ∧
    (∀ (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      IsDevelopment k Λ rIn φd D Ω r φ →
      D ⊆ unionDomain k Λ rIn φd ∧
      EqOn Ω (fun p => (unionFields k Λ rIn φd p).1) D ∧
      EqOn r (fun p => (unionFields k Λ rIn φd p).2.1) D ∧
      EqOn φ (fun p => (unionFields k Λ rIn φd p).2.2) D) := by
  obtain ⟨D₀,Ω₀,r₀,φ₀,h₀⟩ := hex
  have hU := gt21_union_isDevelopment (Development.mk D₀ Ω₀ r₀ φ₀ h₀)
  have hcontains (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ)
      (h : IsDevelopment k Λ rIn φd D Ω r φ) :
      D ⊆ unionDomain k Λ rIn φd ∧
      EqOn Ω (fun p => (unionFields k Λ rIn φd p).1) D ∧
      EqOn r (fun p => (unionFields k Λ rIn φd p).2.1) D ∧
      EqOn φ (fun p => (unionFields k Λ rIn φd p).2.2) D := by
    let d : Development k Λ rIn φd := ⟨D,Ω,r,φ,h⟩
    have he := gt21_union_components d
    exact ⟨fun _ hp => ⟨d,hp⟩,he.1.symm,he.2.1.symm,he.2.2.symm⟩
  refine ⟨hU,⟨⟨hU,?_⟩,?_⟩,hcontains⟩
  · intro D Ω r φ h hsub _ _ _
    exact Subset.antisymm (hcontains D Ω r φ h).1 hsub
  · intro D Ω r φ h
    have he := hcontains D Ω r φ h.1
    exact ⟨(h.2 _ _ _ _ hU he.1 he.2.1 he.2.2.1 he.2.2.2).symm,he.2⟩

end CriticalCollapse.GtChain176
