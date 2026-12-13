module

public import CriticalCollapse.Proofs.C3xCont212.Compatibility

@[expose] public section
namespace CriticalCollapse.C3x213
open Set Filter Topology LocRi191

/-- Graph node GT-CONT-RM, final step of the inclusion proof ("New development ... hence D′ ⊂ D_max"): a classical solution on a
relatively open subset `V` of `K_M` avoiding `Γ_K`, with `r > 0`, agreeing with
the maximal mixed development on the overlap and such that `D_max ∪ V` is
b-past, is absorbed by `D_max`. -/
theorem gtContRM_absorb {k : ℕ} {Λ uM uS XM : ℝ}
    (hu : uM < uS) (hv : uS < XM)
    {a : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment k Λ (Geom.kM uM uS XM)
      (Geom.dataM uM uS XM) centerLine a Ωd rd φd)
    (hmax : IsMaximalBackwardDevelopment d)
    {V : Set (ℝ × ℝ)} {ΩV rV φV : ℝ × ℝ → ℝ}
    (hVO : ∃ O, IsOpen O ∧ V = O ∩ Geom.kM uM uS XM)
    (hVΓ : ∀ p ∈ V, p ∉ centerLine)
    (hsol : IsDoubleNullSolution k Λ V ΩV rV φV)
    (hpos : ∀ p ∈ V, 0 < rV p)
    (hagree : EqOn ΩV d.lapse (d.domain ∩ V) ∧ EqOn rV d.radius (d.domain ∩ V) ∧
      EqOn φV d.scalar (d.domain ∩ V))
    (hpast : Geom.IsBPast (Geom.kM uM uS XM) (d.domain ∪ V)) :
    V ⊆ d.domain := by
  classical
  obtain ⟨OV,hOV,hVO⟩ := hVO
  obtain ⟨Od,hOd,hdO⟩ := d.relativeOpen
  let K := Geom.kM uM uS XM
  let E := d.domain ∪ V
  have hVK : V ⊆ K := fun p hp => (hVO ▸ hp).2
  have hEK : E ⊆ K := fun p hp => hp.elim (fun hh => d.sub hh) (fun hh => hVK hh)
  have hEO : E = (Od ∪ OV) ∩ K := by
    ext p
    constructor
    · intro hp
      exact ⟨hp.elim (fun hh => Or.inl ((hdO ▸ hh).1)) (fun hh => Or.inr ((hVO ▸ hh).1)),
        hEK hp⟩
    · rintro ⟨hp,hpK⟩
      exact hp.elim (fun hh => Or.inl (hdO ▸ ⟨hh,hpK⟩)) (fun hh => Or.inr (hVO ▸ ⟨hh,hpK⟩))
  let Ω := fun p => if p ∈ d.domain then d.lapse p else ΩV p
  let r := fun p => if p ∈ d.domain then d.radius p else rV p
  let φ := fun p => if p ∈ d.domain then d.scalar p else φV p
  have heD : EqOn Ω d.lapse d.domain ∧ EqOn r d.radius d.domain ∧
      EqOn φ d.scalar d.domain :=
    ⟨fun p hp => ite_eq_left hp,fun p hp => ite_eq_left hp,fun p hp => ite_eq_left hp⟩
  have heV : EqOn Ω ΩV V ∧ EqOn r rV V ∧ EqOn φ φV V := by
    have hh (p : ℝ × ℝ) (hp : p ∈ V) : Ω p = ΩV p ∧ r p = rV p ∧ φ p = φV p := by
      by_cases hd : p ∈ d.domain
      · simp only [Ω,r,φ,ite_eq_left hd]
        exact ⟨(hagree.1 ⟨hd,hp⟩).symm,(hagree.2.1 ⟨hd,hp⟩).symm,(hagree.2.2 ⟨hd,hp⟩).symm⟩
      · simp only [Ω,r,φ,ite_eq_right hd,and_self]
    exact ⟨fun p hp => (hh p hp).1,fun p hp => (hh p hp).2.1,fun p hp => (hh p hp).2.2⟩
  have hsolE : IsDoubleNullSolution k Λ E Ω r φ := by
    have hUE : UniqueDiffOn ℝ E := by
      rw [hEO,inter_comm]
      exact (gtContU_uniqueDiff_kM hu hv).inter (hOd.union hOV)
    apply doubleNullSolution_of_local_models d.solution.1 hUE
    intro p hp
    rcases hp with hp | hp
    · refine ⟨d.domain,d.lapse,d.radius,d.scalar,hp,d.solution,?_,heD⟩
      filter_upwards [hOd.mem_nhds ((hdO ▸ hp).1)] with q hq
      exact propext ⟨Or.inl,fun hqE => hdO ▸ ⟨hq,hEK hqE⟩⟩
    · refine ⟨V,ΩV,rV,φV,hp,hsol,?_,heV⟩
      filter_upwards [hOV.mem_nhds ((hVO ▸ hp).1)] with q hq
      exact propext ⟨Or.inr,fun hqE => hVO ▸ ⟨hq,hEK hqE⟩⟩
  have hdataE : EqOn Ω Ωd (Geom.dataM uM uS XM) ∧
      EqOn r rd (Geom.dataM uM uS XM) ∧ EqOn φ φd (Geom.dataM uM uS XM) :=
    ⟨fun p hp => (heD.1 (d.contains hp)).trans (d.data.1 hp),
      fun p hp => (heD.2.1 (d.contains hp)).trans (d.data.2.1 hp),
      fun p hp => (heD.2.2 (d.contains hp)).trans (d.data.2.2 hp)⟩
  have hpositive : ∀ p ∈ E, p ∉ centerLine → 0 < r p := by
    intro p hp hn
    rcases hp with hp | hp
    · rw [heD.2.1 hp]
      exact d.positive p hp hn
    · rw [heV.2.1 hp]
      exact hpos p hp
  have hcentre : ∀ p ∈ E ∩ centerLine, r p = 0 ∧
      partialV E r p = 1/2 ∧ Ω p = 1 ∧ φ p = a p.1 := by
    intro p hp
    have hpd : p ∈ d.domain := hp.1.elim id (fun hpV => False.elim (hVΓ p hpV hp.2))
    have hc := d.centre p ⟨hpd,hp.2⟩
    have heg : d.domain =ᶠ[𝓝 p] E := by
      filter_upwards [hOd.mem_nhds ((hdO ▸ hpd).1)] with q hq
      exact propext ⟨Or.inl,fun hqE => hdO ▸ ⟨hq,hEK hqE⟩⟩
    have hrg : r =ᶠ[𝓝[E] p] d.radius := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (hOd.mem_nhds ((hdO ▸ hpd).1))] with q hqE hqO
      exact heD.2.1 (hdO ▸ ⟨hqO,hEK hqE⟩)
    have hvEq : partialV E r p = partialV d.domain d.radius p := by
      unfold partialV
      rw [hrg.fderivWithin_eq (heD.2.1 hpd),
        fderivWithin_congr_set heg.symm]
    exact ⟨(heD.2.1 hpd).trans hc.1,hvEq.trans hc.2.1,
      (heD.1 hpd).trans hc.2.2.1,(heD.2.2 hpd).trans hc.2.2.2⟩
  let f : BackwardDevelopment k Λ (Geom.kM uM uS XM)
      (Geom.dataM uM uS XM) centerLine a Ωd rd φd :=
    ⟨E,Ω,r,φ,hEK,⟨Od ∪ OV,hOd.union hOV,hEO⟩,hpast,
      fun _ hp => Or.inl (d.contains hp),hsolE,hdataE,hpositive,hcentre⟩
  have hfeq : f.domain = d.domain := hmax f (fun _ hp => Or.inl hp)
    heD.1.symm heD.2.1.symm heD.2.2.symm
  intro p hp
  exact hfeq ▸ (show p ∈ f.domain from Or.inr hp)

/-- Graph node GT-CONT-RM, inclusion on every part of
the induced rectangle that needs no extension beyond `R′`: the points of
`D_max^{R′}` off the data edges whose outer coordinates are strictly inside
`R′` or lie on `∂K_M` (the source's `h = 0` directions) belong to `D_max`. -/
theorem gtContRM_kMEdges {k : ℕ} {Λ u₁ u₂ ξ₁ ξ₂ uM uS XM : ℝ}
    (hu : uM < uS) (hv : uS < XM)
    {a : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment k Λ (Geom.kM uM uS XM)
      (Geom.dataM uM uS XM) centerLine a Ωd rd φd)
    (hmax : IsMaximalBackwardDevelopment d)
    (hR : Geom.kR u₁ u₂ ξ₁ ξ₂ ⊆ Geom.kM uM uS XM \ centerLine)
    (hdata : Geom.dataR u₁ u₂ ξ₁ ξ₂ ⊆ d.domain)
    (e : BackwardDevelopment k Λ (Geom.kR u₁ u₂ ξ₁ ξ₂)
      (Geom.dataR u₁ u₂ ξ₁ ξ₂) ∅ a d.lapse d.radius d.scalar) :
    e.domain ∩ {p | (u₁ < p.1 ∨ u₁ = uM) ∧ p.1 < u₂ ∧ ξ₁ < p.2 ∧
      (p.2 < ξ₂ ∨ ξ₂ = XM)} ⊆ d.domain := by
  classical
  let K := Geom.kM uM uS XM
  let W : Set (ℝ × ℝ) := {p | (u₁ < p.1 ∨ u₁ = uM) ∧ p.1 < u₂ ∧ ξ₁ < p.2 ∧
      (p.2 < ξ₂ ∨ ξ₂ = XM)}
  let V := e.domain ∩ W
  obtain ⟨Oe,hOe,heO⟩ := e.relativeOpen
  let A : Set (ℝ × ℝ) := if u₁ = uM then univ else {p | u₁ < p.1}
  let B : Set (ℝ × ℝ) := if ξ₂ = XM then univ else {p | p.2 < ξ₂}
  have hA : IsOpen A := by
    dsimp only [A]; split_ifs
    · exact isOpen_univ
    · exact isOpen_lt continuous_const continuous_fst
  have hB : IsOpen B := by
    dsimp only [B]; split_ifs
    · exact isOpen_univ
    · exact isOpen_lt continuous_snd continuous_const
  let O := Oe ∩ A ∩ B ∩ {p | p.1 < u₂} ∩ {p | ξ₁ < p.2}
  have hO : IsOpen O :=
    (((hOe.inter hA).inter hB).inter (isOpen_lt continuous_fst continuous_const)).inter
      (isOpen_lt continuous_const continuous_snd)
  have hVO : V = O ∩ K := by
    ext p
    constructor
    · rintro ⟨hpe,hW1,hW2,hW3,hW4⟩
      have hpR := e.sub hpe
      refine ⟨⟨⟨⟨⟨(heO ▸ hpe).1,?_⟩,?_⟩,hW2⟩,hW3⟩,(hR hpR).1⟩
      · dsimp only [A]; split_ifs with h
        · trivial
        · exact hW1.resolve_right h
      · dsimp only [B]; split_ifs with h
        · trivial
        · exact hW4.resolve_right h
    · rintro ⟨⟨⟨⟨⟨hpO,hpA⟩,hpB⟩,hp2⟩,hp3⟩,hpK⟩
      have h1 : u₁ < p.1 ∨ u₁ = uM := by
        by_cases h : u₁ = uM
        · exact Or.inr h
        · simp only [A,h,↓reduceIte] at hpA; exact Or.inl hpA
      have h4 : p.2 < ξ₂ ∨ ξ₂ = XM := by
        by_cases h : ξ₂ = XM
        · exact Or.inr h
        · simp only [B,h,↓reduceIte] at hpB; exact Or.inl hpB
      have hpR : p ∈ Geom.kR u₁ u₂ ξ₁ ξ₂ := by
        refine ⟨⟨?_,hp2.le⟩,hp3.le,?_⟩
        · rcases h1 with h | h
          · exact h.le
          · rw [h]; exact hpK.1
        · rcases h4 with h | h
          · exact h.le
          · rw [h]; exact hpK.2.2.2
      exact ⟨heO ▸ ⟨hpO,hpR⟩,h1,hp2,hp3,h4⟩
  have hUV : UniqueDiffOn ℝ V := by
    rw [hVO,inter_comm]
    exact (gtContU_uniqueDiff_kM hu hv).inter hO
  have heq := C3xCont212.gtContRM_agreement d hR hdata e
  have hpast : Geom.IsBPast K (d.domain ∪ V) := by
    refine ⟨fun p hp => hp.elim (fun hh => d.sub hh) (fun hh => (hR (e.sub hh.1)).1),?_⟩
    intro p hp q hq hqp
    rcases hp with hp | hp
    · exact Or.inl (d.past.2 p hp q hq hqp)
    · have hpR := e.sub hp.1
      by_cases hqu : u₂ ≤ q.1
      · have hpt : (u₂,max ξ₁ q.2) ∈ Geom.dataR u₁ u₂ ξ₁ ξ₂ := by
          left
          exact ⟨rfl,le_max_left _ _,max_le (hpR.2.1.trans hpR.2.2) (hqp.2.trans hpR.2.2)⟩
        exact Or.inl (d.past.2 _ (hdata hpt) q hq ⟨hqu,le_max_right _ _⟩)
      by_cases hqv : q.2 ≤ ξ₁
      · have hpt : (q.1,ξ₁) ∈ Geom.dataR u₁ u₂ ξ₁ ξ₂ :=
          Or.inr ⟨⟨hpR.1.1.trans hqp.1,le_of_not_ge hqu⟩,rfl⟩
        exact Or.inl (d.past.2 _ (hdata hpt) q hq ⟨le_rfl,hqv⟩)
      have hqR : q ∈ Geom.kR u₁ u₂ ξ₁ ξ₂ :=
        ⟨⟨hpR.1.1.trans hqp.1,(lt_of_not_ge hqu).le⟩,(lt_of_not_ge hqv).le,
          hqp.2.trans hpR.2.2⟩
      refine Or.inr ⟨e.past.2 p hp.1 q hqR hqp,?_,lt_of_not_ge hqu,lt_of_not_ge hqv,?_⟩
      · rcases hp.2.1 with h | h
        · exact Or.inl (h.trans_le hqp.1)
        · exact Or.inr h
      · rcases hp.2.2.2.2 with h | h
        · exact Or.inl (hqp.2.trans_lt h)
        · exact Or.inr h
  have hsub := gtContRM_absorb hu hv d hmax (V := V) (ΩV := e.lapse) (rV := e.radius)
    (φV := e.scalar) ⟨O,hO,hVO⟩
    (fun p hp => (hR (e.sub hp.1)).2)
    (Model2.isDoubleNullSolution_mono e.solution (fun p hp => hp.1) hUV)
    (fun p hp => e.positive p hp.1 (by simp))
    ⟨fun p hp => (heq.1 ⟨hp.1,hp.2.1⟩).symm,fun p hp => (heq.2.1 ⟨hp.1,hp.2.1⟩).symm,
      fun p hp => (heq.2.2 ⟨hp.1,hp.2.1⟩).symm⟩
    hpast
  exact hsub

/-- Graph node GT-CONT-RM, in the case where both
outer edges of `R′` lie on `∂K_M` (`u₁′ = u₁`, `ξ₂′ = X₂`): the two forms give
the same solution, and `D_max^{R′} ⊂ D_max`. -/
theorem gtContRM_of_boundaryEdges {k : ℕ} {Λ u₁ u₂ ξ₁ ξ₂ uM uS XM : ℝ}
    (hu : uM < uS) (hv : uS < XM)
    {a : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment k Λ (Geom.kM uM uS XM)
      (Geom.dataM uM uS XM) centerLine a Ωd rd φd)
    (hmax : IsMaximalBackwardDevelopment d)
    (hR : Geom.kR u₁ u₂ ξ₁ ξ₂ ⊆ Geom.kM uM uS XM \ centerLine)
    (hdata : Geom.dataR u₁ u₂ ξ₁ ξ₂ ⊆ d.domain)
    (hleft : u₁ = uM) (htop : ξ₂ = XM)
    (e : BackwardDevelopment k Λ (Geom.kR u₁ u₂ ξ₁ ξ₂)
      (Geom.dataR u₁ u₂ ξ₁ ξ₂) ∅ a d.lapse d.radius d.scalar) :
    (EqOn e.lapse d.lapse (e.domain ∩ d.domain) ∧
      EqOn e.radius d.radius (e.domain ∩ d.domain) ∧
      EqOn e.scalar d.scalar (e.domain ∩ d.domain)) ∧
    e.domain ⊆ d.domain := by
  have heq := C3xCont212.gtContRM_agreement d hR hdata e
  refine ⟨⟨fun p hp => (heq.1 ⟨hp.2,hp.1⟩).symm,fun p hp => (heq.2.1 ⟨hp.2,hp.1⟩).symm,
    fun p hp => (heq.2.2 ⟨hp.2,hp.1⟩).symm⟩,?_⟩
  intro p hp
  have hpR := e.sub hp
  by_cases h2 : p.1 = u₂
  · exact hdata (Or.inl ⟨h2,hpR.2⟩)
  by_cases h1 : ξ₁ = p.2
  · exact hdata (Or.inr ⟨hpR.1,h1.symm⟩)
  exact gtContRM_kMEdges hu hv d hmax hR hdata e
    ⟨hp,Or.inr hleft,lt_of_le_of_ne hpR.1.2 h2,lt_of_le_of_ne hpR.2.1 h1,Or.inr htop⟩

end CriticalCollapse.C3x213
