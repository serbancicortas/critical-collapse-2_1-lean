module

public import CriticalCollapse.Proofs.Slab266.Geometry
public import CriticalCollapse.Proofs.Gcc258.Pasting
public import CriticalCollapse.Proofs.LocRi191.BackwardUnion

@[expose] public section
namespace CriticalCollapse.Slab266
open Set Filter Topology LocRi191

/-- Graph node GT-CONT-SLAB, new development and maximality
: a compatible positive classical strip is absorbed
by the maximal backward development once the source patch is relatively
open and backward past. The proof constructs the glued development,
including the frozen within-domain centre derivative, before using maximality.
The geometry and compatibility premises are intermediate proof steps,
not additional hypotheses proposed for the graph-node export. -/
theorem gtContSlab_absorbPatch {k : ℕ} {Λ u₁ X₂ l t b h : ℝ}
    {K A G : Set (ℝ × ℝ)} {a : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment k Λ K A G a Ωd rd φd)
    (hmax : IsMaximalBackwardDevelopment d)
    (hK : UniqueDiffOn ℝ K)
    (hKbounds : ∀ p ∈ K, u₁ ≤ p.1 ∧ p.2 ≤ X₂)
    (hQ : Icc (max u₁ l) t ×ˢ Icc b h ⊆ K \ G)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution k Λ (Icc (max u₁ l) t ×ˢ Icc b h) Ω r φ)
    (hpos : ∀ p ∈ Icc (max u₁ l) t ×ˢ Icc b h, 0 < r p)
    (hag : EqOn d.lapse Ω (d.domain ∩ (Icc (max u₁ l) t ×ˢ Icc b h)) ∧
      EqOn d.radius r (d.domain ∩ (Icc (max u₁ l) t ×ˢ Icc b h)) ∧
      EqOn d.scalar φ (d.domain ∩ (Icc (max u₁ l) t ×ˢ Icc b h)))
    (hside : ∀ p ∈ slabPatch K l t b h X₂, p.1 = t ∨ p.2 = b → p ∈ d.domain)
    (hpast : Geom.IsBPast K (d.domain ∪ slabPatch K l t b h X₂)) :
    slabPatch K l t b h X₂ ⊆ d.domain := by
  let Q := Icc (max u₁ l) t ×ˢ Icc b h
  let E := d.domain ∪ slabPatch K l t b h X₂
  have hEK : E ⊆ K := hpast.1
  obtain ⟨O,hO,hEO⟩ := gtContSlab_relativeOpen d.relativeOpen hside
  have hEU : UniqueDiffOn ℝ E := by
    change UniqueDiffOn ℝ (d.domain ∪ slabPatch K l t b h X₂)
    rw [hEO,inter_comm]
    exact hK.inter hO
  have hPQ : slabPatch K l t b h X₂ ⊆ Q := by
    intro p hp
    exact ⟨⟨max_le (hKbounds p hp.1).1 hp.2.1.le,hp.2.2.1⟩,
      hp.2.2.2.1,hp.2.2.2.2.elim (fun h => h.le) (fun he => he ▸ (hKbounds p hp.1).2)⟩
  have hnd : ∀ p ∈ d.domain, d.domain ∈ 𝓝[E] p := by
    obtain ⟨Od,hOd,hd⟩ := d.relativeOpen
    intro p hp
    have hpO : p ∈ Od := (hd ▸ hp).1
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (hOd.mem_nhds hpO)] with q hq hqO
    exact hd ▸ ⟨hqO,hEK hq⟩
  have hnq : ∀ p ∈ slabPatch K l t b h X₂, p ∉ d.domain → Q ∈ 𝓝[E] p := by
    intro p hp hn
    have hpt : p.1 < t := lt_of_le_of_ne hp.2.2.1
      (fun he => hn (hside p hp (Or.inl he)))
    have hpb : b < p.2 := lt_of_le_of_ne hp.2.2.2.1
      (fun he => hn (hside p hp (Or.inr he.symm)))
    have hupper : {q : ℝ × ℝ | q.2 < h ∨ h = X₂} ∈ 𝓝 p := by
      rcases hp.2.2.2.2 with hh | he
      · exact mem_of_superset ((isOpen_lt continuous_snd continuous_const).mem_nhds hh)
          (fun _ hh => Or.inl hh)
      · exact Filter.Eventually.of_forall (fun _ => Or.inr he)
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const continuous_fst).mem_nhds hp.2.1),
      mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_fst continuous_const).mem_nhds hpt),
      mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const continuous_snd).mem_nhds hpb),
      mem_nhdsWithin_of_mem_nhds hupper] with q hq hql hqt hqb hqh
    exact ⟨⟨max_le (hKbounds q (hEK hq)).1 hql.le,hqt.le⟩,
      hqb.le,hqh.elim (fun hh => hh.le) (fun he => he ▸ (hKbounds q (hEK hq)).2)⟩
  let S : Bool → Set (ℝ × ℝ) := fun i => if i then Q else d.domain
  let Ωi : Bool → ℝ × ℝ → ℝ := fun i => if i then Ω else d.lapse
  let ri : Bool → ℝ × ℝ → ℝ := fun i => if i then r else d.radius
  let φi : Bool → ℝ × ℝ → ℝ := fun i => if i then φ else d.scalar
  have hsol : ∀ i, IsDoubleNullSolution k Λ (S i) (Ωi i) (ri i) (φi i) := by
    intro i
    cases i
    · exact d.solution
    · exact hs
  have hcov : ∀ p ∈ E, ∃ i, p ∈ S i ∧ S i ∈ 𝓝[E] p := by
    intro p hp
    by_cases hd : p ∈ d.domain
    · exact ⟨false,hd,hnd p hd⟩
    · have hpP := hp.resolve_left hd
      exact ⟨true,hPQ hpP,hnq p hpP hd⟩
  have hcompat : ∀ i j, EqOn (Ωi i) (Ωi j) (S i ∩ S j) ∧
      EqOn (ri i) (ri j) (S i ∩ S j) ∧ EqOn (φi i) (φi j) (S i ∩ S j) := by
    intro i j
    cases i <;> cases j
    · exact ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩
    · exact hag
    · exact ⟨fun p hp => (hag.1 ⟨hp.2,hp.1⟩).symm,
        fun p hp => (hag.2.1 ⟨hp.2,hp.1⟩).symm,
        fun p hp => (hag.2.2 ⟨hp.2,hp.1⟩).symm⟩
    · exact ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩
  obtain ⟨Ω₀,r₀,φ₀,h₀,he,hder⟩ := Gcc258.gtContC_paste d.solution.1 hEU
    S Ωi ri φi hsol hcov hcompat
  have heD : EqOn Ω₀ d.lapse d.domain ∧ EqOn r₀ d.radius d.domain ∧
      EqOn φ₀ d.scalar d.domain :=
    ⟨fun p hp => (he false).1 ⟨Or.inl hp,hp⟩,
      fun p hp => (he false).2.1 ⟨Or.inl hp,hp⟩,
      fun p hp => (he false).2.2 ⟨Or.inl hp,hp⟩⟩
  let e : BackwardDevelopment k Λ K A G a Ωd rd φd := {
    domain := E, lapse := Ω₀, radius := r₀, scalar := φ₀,
    sub := hEK, relativeOpen := ⟨O,hO,hEO⟩, past := hpast,
    contains := fun _ hp => Or.inl (d.contains hp), solution := h₀,
    data := ⟨fun p hp => (heD.1 (d.contains hp)).trans (d.data.1 hp),
      fun p hp => (heD.2.1 (d.contains hp)).trans (d.data.2.1 hp),
      fun p hp => (heD.2.2 (d.contains hp)).trans (d.data.2.2 hp)⟩,
    positive := by
      intro p hp hn
      rcases hp with hp | hp
      · rw [heD.2.1 hp]
        exact d.positive p hp hn
      · rw [(he true).2.1 ⟨Or.inr hp,hPQ hp⟩]
        exact hpos p (hPQ hp),
    centre := by
      intro p hp
      have hd : p ∈ d.domain := hp.1.elim id (fun hh => False.elim ((hQ (hPQ hh)).2 hp.2))
      have hc := d.centre p ⟨hd,hp.2⟩
      exact ⟨(heD.2.1 hd).trans hc.1,
        (hder false p ⟨Or.inl hd,hd⟩ (hnd p hd)).trans hc.2.1,
        (heD.1 hd).trans hc.2.2.1,(heD.2.2 hd).trans hc.2.2.2⟩ }
  have hdom := hmax e (fun _ hp => Or.inl hp) heD.1.symm heD.2.1.symm heD.2.2.symm
  intro p hp
  exact hdom ▸ (show p ∈ e.domain from Or.inr hp)

end CriticalCollapse.Slab266
