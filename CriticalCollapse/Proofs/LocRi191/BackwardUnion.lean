module

public import CriticalCollapse.Proofs.LocRi191.Backward

@[expose] public section
namespace CriticalCollapse.LocRi191
open Set Filter Topology

variable {k : ℕ} {Λ : ℝ} {K A G : Set (ℝ × ℝ)}
  {a : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}

/-- and L259: D_max is the union of all backward domains. -/
def backwardUnionDomain (k : ℕ) (Λ : ℝ) (K A G : Set (ℝ × ℝ))
    (a : ℝ → ℝ) (Ωd rd φd : ℝ × ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ d : BackwardDevelopment k Λ K A G a Ωd rd φd, p ∈ d.domain}

/--: the glued fields, defined on D_max itself. Agreement on
overlaps makes the choice of a development through the point immaterial. -/
noncomputable def backwardUnionFieldsOn (k : ℕ) (Λ : ℝ) (K A G : Set (ℝ × ℝ))
    (a : ℝ → ℝ) (Ωd rd φd : ℝ × ℝ → ℝ)
    (p : backwardUnionDomain k Λ K A G a Ωd rd φd) : ℝ × ℝ × ℝ :=
  let d := Classical.choose p.property
  (d.lapse p, d.radius p, d.scalar p)

/--: arbitrary total extension of the glued fields to
fit the frozen field carrier. The primary fields are backwardUnionFieldsOn;
no value outside D_max is asserted by any conclusion. -/
noncomputable def backwardUnionFields (k : ℕ) (Λ : ℝ) (K A G : Set (ℝ × ℝ))
    (a : ℝ → ℝ) (Ωd rd φd : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ × ℝ := by
  classical
  exact if hp : p ∈ backwardUnionDomain k Λ K A G a Ωd rd φd then
    backwardUnionFieldsOn k Λ K A G a Ωd rd φd ⟨p,hp⟩ else (0,0,0)

/--: maximality in the class of backward developments
with the fixed data, with extension understood as domain and field extension. -/
def IsMaximalBackwardDevelopment (d : BackwardDevelopment k Λ K A G a Ωd rd φd) : Prop :=
  ∀ e : BackwardDevelopment k Λ K A G a Ωd rd φd, d.domain ⊆ e.domain →
    EqOn d.lapse e.lapse d.domain → EqOn d.radius e.radius d.domain →
      EqOn d.scalar e.scalar d.domain → e.domain = d.domain

/-- Graph node GT-CONT-U(b,c): the union assembly
from the overlap-agreement conclusion of part (a). This helper is not a
substitute for proving overlap agreement for the source's two domain types. -/
theorem gtContU_union_of_overlapAgreement
    (d₀ : BackwardDevelopment k Λ K A G a Ωd rd φd)
    (hagree : ∀ d e : BackwardDevelopment k Λ K A G a Ωd rd φd,
      EqOn d.lapse e.lapse (d.domain ∩ e.domain) ∧
        EqOn d.radius e.radius (d.domain ∩ e.domain) ∧
        EqOn d.scalar e.scalar (d.domain ∩ e.domain)) :
    ∃ m : BackwardDevelopment k Λ K A G a Ωd rd φd,
      m.domain = backwardUnionDomain k Λ K A G a Ωd rd φd ∧
      IsMaximalBackwardDevelopment m ∧
      (∀ d : BackwardDevelopment k Λ K A G a Ωd rd φd,
        d.domain ⊆ m.domain ∧ EqOn m.lapse d.lapse d.domain ∧
          EqOn m.radius d.radius d.domain ∧ EqOn m.scalar d.scalar d.domain) ∧
      (∀ d : BackwardDevelopment k Λ K A G a Ωd rd φd,
        IsMaximalBackwardDevelopment d → d.domain = m.domain ∧
          EqOn d.lapse m.lapse d.domain ∧ EqOn d.radius m.radius d.domain ∧
          EqOn d.scalar m.scalar d.domain) := by
  classical
  let U := backwardUnionDomain k Λ K A G a Ωd rd φd
  let F := backwardUnionFields k Λ K A G a Ωd rd φd
  have hsub (d : BackwardDevelopment k Λ K A G a Ωd rd φd) : d.domain ⊆ U :=
    fun p hp => ⟨d,hp⟩
  have hUK : U ⊆ K := by rintro p ⟨d,hp⟩; exact d.sub hp
  have heq (d : BackwardDevelopment k Λ K A G a Ωd rd φd) {p : ℝ × ℝ}
      (hp : p ∈ d.domain) : F p = (d.lapse p,d.radius p,d.scalar p) := by
    have hpU : p ∈ U := ⟨d,hp⟩
    change backwardUnionFields k Λ K A G a Ωd rd φd p = _
    rw [backwardUnionFields, dite_eq_left (show p ∈ backwardUnionDomain k Λ K A G a Ωd rd φd from hpU)]
    dsimp only [backwardUnionFieldsOn]
    have hh := hagree (Classical.choose hpU) d
    have hm := Classical.choose_spec hpU
    exact Prod.ext (hh.1 ⟨hm,hp⟩) (Prod.ext (hh.2.1 ⟨hm,hp⟩) (hh.2.2 ⟨hm,hp⟩))
  have he (d : BackwardDevelopment k Λ K A G a Ωd rd φd) :
      EqOn (fun p => (F p).1) d.lapse d.domain ∧
        EqOn (fun p => (F p).2.1) d.radius d.domain ∧
        EqOn (fun p => (F p).2.2) d.scalar d.domain :=
    ⟨fun p hp => congrArg Prod.fst (heq d hp),
      fun p hp => congrArg (fun x => x.2.1) (heq d hp),
      fun p hp => congrArg (fun x => x.2.2) (heq d hp)⟩
  let O := fun d : BackwardDevelopment k Λ K A G a Ωd rd φd =>
    Classical.choose d.relativeOpen
  have hO (d : BackwardDevelopment k Λ K A G a Ωd rd φd) :
      IsOpen (O d) ∧ d.domain = O d ∩ K := Classical.choose_spec d.relativeOpen
  have hopen : ∃ V, IsOpen V ∧ U = V ∩ K := by
    refine ⟨⋃ d, O d, isOpen_iUnion (fun d => (hO d).1), ?_⟩
    ext p
    constructor
    · rintro ⟨d,hp⟩
      rw [(hO d).2] at hp
      exact ⟨mem_iUnion.mpr ⟨d,hp.1⟩, hp.2⟩
    · rintro ⟨hp,hK⟩
      obtain ⟨d,hd⟩ := mem_iUnion.mp hp
      exact ⟨d,(hO d).2 ▸ ⟨hd,hK⟩⟩
  have hgerm (d : BackwardDevelopment k Λ K A G a Ωd rd φd) {p : ℝ × ℝ}
      (hp : p ∈ d.domain) : d.domain =ᶠ[𝓝 p] U := by
    have hpO : p ∈ O d := ((hO d).2 ▸ hp).1
    apply CextO.set_germ_of_mem_nhdsWithin (hsub d)
    apply mem_of_superset (inter_mem_nhdsWithin U ((hO d).1.mem_nhds hpO))
    rintro q ⟨hqU,hqO⟩
    rw [(hO d).2]
    exact ⟨hqO,hUK hqU⟩
  have hreg {n : WithTop ℕ∞} {f : ℝ × ℝ → ℝ}
      (fd : BackwardDevelopment k Λ K A G a Ωd rd φd → (ℝ × ℝ → ℝ))
      (hc : ∀ d, ContDiffOn ℝ n (fd d) d.domain)
      (he : ∀ d, EqOn f (fd d) d.domain) : ContDiffOn ℝ n f U := by
    rintro p ⟨d,hp⟩
    exact ((hc d p hp).congr_of_mem (he d) hp).congr_set (hgerm d hp)
  have hfields (d : BackwardDevelopment k Λ K A G a Ωd rd φd) {p : ℝ × ℝ}
      (hp : p ∈ d.domain) :
      d.lapse =ᶠ[𝓝[d.domain] p] (fun q => (F q).1) ∧
        d.radius =ᶠ[𝓝[d.domain] p] (fun q => (F q).2.1) ∧
        d.scalar =ᶠ[𝓝[d.domain] p] (fun q => (F q).2.2) :=
    ⟨Filter.eventually_of_mem self_mem_nhdsWithin (fun q hq => ((he d).1 hq).symm),
      Filter.eventually_of_mem self_mem_nhdsWithin (fun q hq => ((he d).2.1 hq).symm),
      Filter.eventually_of_mem self_mem_nhdsWithin (fun q hq => ((he d).2.2 hq).symm)⟩
  have hsolution : IsDoubleNullSolution k Λ U (fun p => (F p).1)
      (fun p => (F p).2.1) (fun p => (F p).2.2) := by
    apply Model2.pDoubleNullSystem_iff.mpr
    refine ⟨d₀.solution.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro p ⟨d,hp⟩
      exact (d.solution.2.1 p hp).mono (hsub d)
    · exact hreg BackwardDevelopment.lapse (fun d => d.solution.2.2.1) (fun d => (he d).1)
    · exact hreg BackwardDevelopment.radius (fun d => d.solution.2.2.2.1) (fun d => (he d).2.1)
    · exact hreg BackwardDevelopment.scalar (fun d => d.solution.2.2.2.2.1) (fun d => (he d).2.2)
    · rintro p ⟨d,hp⟩
      rw [heq d hp]
      exact d.solution.2.2.2.2.2.1 p hp
    · rintro p ⟨d,hp⟩
      have hf := hfields d hp
      exact CextO.doubleNullSystemAt_germ (hgerm d hp) hf.1 hf.2.1 hf.2.2
        ((he d).1 hp).symm ((he d).2.1 hp).symm ((he d).2.2 hp).symm
        ((Model2.pDoubleNullSystem_iff.mp d.solution).2.2.2.2.2.2 p hp)
  let m : BackwardDevelopment k Λ K A G a Ωd rd φd := {
    domain := U, lapse := fun p => (F p).1, radius := fun p => (F p).2.1,
    scalar := fun p => (F p).2.2, sub := hUK, relativeOpen := hopen,
    past := ⟨hUK, by
      rintro p ⟨d,hp⟩ q hq hb
      exact ⟨d,d.past.2 p hp q hq hb⟩⟩,
    contains := fun p hp => ⟨d₀,d₀.contains hp⟩,
    solution := hsolution,
    data := ⟨fun p hp => ((he d₀).1 (d₀.contains hp)).trans (d₀.data.1 hp),
      fun p hp => ((he d₀).2.1 (d₀.contains hp)).trans (d₀.data.2.1 hp),
      fun p hp => ((he d₀).2.2 (d₀.contains hp)).trans (d₀.data.2.2 hp)⟩,
    positive := by
      rintro p ⟨d,hp⟩ hn
      rw [heq d hp]
      exact d.positive p hp hn,
    centre := by
      rintro p ⟨⟨d,hp⟩,hG⟩
      have hc := d.centre p ⟨hp,hG⟩
      have hf := hfields d hp
      refine ⟨((he d).2.1 hp).trans hc.1, ?_,
        ((he d).1 hp).trans hc.2.2.1, ((he d).2.2 hp).trans hc.2.2.2⟩
      rw [← CextO.partialV_germ_eq (hgerm d hp) hf.2.1 ((he d).2.1 hp).symm]
      exact hc.2.1 }
  have hcontains (d : BackwardDevelopment k Λ K A G a Ωd rd φd) :
      d.domain ⊆ m.domain ∧ EqOn m.lapse d.lapse d.domain ∧
        EqOn m.radius d.radius d.domain ∧ EqOn m.scalar d.scalar d.domain := ⟨hsub d, he d⟩
  have hmax : IsMaximalBackwardDevelopment m := by
    intro e hsub _ _ _
    exact Subset.antisymm (hcontains e).1 hsub
  refine ⟨m,rfl,hmax,hcontains,?_⟩
  intro d hd
  have hh := hcontains d
  exact ⟨(hd m hh.1 hh.2.1.symm hh.2.2.1.symm hh.2.2.2.symm).symm,
    hh.2.1.symm, hh.2.2.1.symm, hh.2.2.2.symm⟩

end CriticalCollapse.LocRi191
