module

public import CriticalCollapse.Proofs.LocRi191.Continuation
public import CriticalCollapse.Proofs.LocRi191.Gluing

@[expose] public section
namespace CriticalCollapse.C3xCont212
open Set Filter Topology LocRi191

/-- Graph node GT-CONT-RM, agreement clause:
a mixed backward solution and the induced rectangle solution agree on their
overlap, by GT-17 on the compact backward rectangle. No maximality is needed. -/
theorem gtContRM_agreement {k : ℕ} {Λ u₁ u₂ ξ₁ ξ₂ : ℝ}
    {uM uS XM : ℝ} {a : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment k Λ (Geom.kM uM uS XM)
      (Geom.dataM uM uS XM) centerLine a Ωd rd φd)
    (hR : Geom.kR u₁ u₂ ξ₁ ξ₂ ⊆ Geom.kM uM uS XM \ centerLine)
    (_hdata : Geom.dataR u₁ u₂ ξ₁ ξ₂ ⊆ d.domain)
    (e : BackwardDevelopment k Λ (Geom.kR u₁ u₂ ξ₁ ξ₂)
      (Geom.dataR u₁ u₂ ξ₁ ξ₂) ∅ a d.lapse d.radius d.scalar) :
    EqOn d.lapse e.lapse (d.domain ∩ e.domain) ∧
      EqOn d.radius e.radius (d.domain ∩ e.domain) ∧
      EqOn d.scalar e.scalar (d.domain ∩ e.domain) := by
  have heq : ∀ p ∈ d.domain ∩ e.domain,
      d.lapse p = e.lapse p ∧ d.radius p = e.radius p ∧ d.scalar p = e.scalar p := by
    intro p hp
    have hpK := e.sub hp.2
    have hL : ∀ v ∈ Icc ξ₁ p.2, (u₂,v) ∈ Geom.dataR u₁ u₂ ξ₁ ξ₂ := by
      intro v hv
      exact Or.inl ⟨rfl, hv.1, hv.2.trans hpK.2.2⟩
    have hB : ∀ u ∈ Icc p.1 u₂, (u,ξ₁) ∈ Geom.dataR u₁ u₂ ξ₁ ξ₂ := by
      intro u hu
      exact Or.inr ⟨⟨hpK.1.1.trans hu.1, hu.2⟩, rfl⟩
    have hed (q : ℝ × ℝ) (hq : q ∈ Geom.dataR u₁ u₂ ξ₁ ξ₂) :
        d.lapse q = e.lapse q ∧ d.radius q = e.radius q ∧ d.scalar q = e.scalar q :=
      ⟨(e.data.1 hq).symm, (e.data.2.1 hq).symm, (e.data.2.2 hq).symm⟩
    by_cases hu : p.1 = u₂
    · exact hed p (Or.inl ⟨hu, hpK.2⟩)
    by_cases hv : ξ₁ = p.2
    · exact hed p (Or.inr ⟨hpK.1, hv.symm⟩)
    let Q := Icc p.1 u₂ ×ˢ Icc ξ₁ p.2
    have hQ : UniqueDiffOn ℝ Q :=
      (uniqueDiffOn_Icc (lt_of_le_of_ne hpK.1.2 hu)).prod
        (uniqueDiffOn_Icc (lt_of_le_of_ne hpK.2.1 hv))
    have hsubR : Q ⊆ Geom.kR u₁ u₂ ξ₁ ξ₂ := by
      intro q hq
      exact ⟨⟨hpK.1.1.trans hq.1.1, hq.1.2⟩,
        ⟨hq.2.1, hq.2.2.trans hpK.2.2⟩⟩
    have hdsub : Q ⊆ d.domain := by
      intro q hq
      exact d.past.2 p hp.1 q (hR (hsubR hq)).1 ⟨hq.1.1, hq.2.2⟩
    have hesub : Q ⊆ e.domain := by
      intro q hq
      exact e.past.2 p hp.2 q (hsubR hq) ⟨hq.1.1, hq.2.2⟩
    have hd := Model2.isDoubleNullSolution_mono d.solution hdsub hQ
    have he := Model2.isDoubleNullSolution_mono e.solution hesub hQ
    have heq := Bnc181.bnc04_rectangle_eq (Ne.symm hu) hv hd he
      (by simpa only [uIcc_of_ge hpK.1.2, uIcc_of_le hpK.2.1] using (Subset.rfl : Q ⊆ Q))
      (fun q hq => d.positive q (hdsub (by
        simpa only [uIcc_of_ge hpK.1.2, uIcc_of_le hpK.2.1] using hq)) (hR (hsubR (by
        simpa only [uIcc_of_ge hpK.1.2, uIcc_of_le hpK.2.1] using hq))).2)
      (fun q hq => e.positive q (hesub (by
        simpa only [uIcc_of_ge hpK.1.2, uIcc_of_le hpK.2.1] using hq)) (by simp))
      (fun v hv => hed _ (hL v (by simpa only [uIcc_of_le hpK.2.1] using hv)))
      (fun u hu => hed _ (hB u (by simpa only [uIcc_of_ge hpK.1.2] using hu)))
    exact heq p (by simpa only [uIcc_of_ge hpK.1.2, uIcc_of_le hpK.2.1] using
      (show p ∈ Q from ⟨⟨le_rfl, hpK.1.2⟩, hpK.2.1, le_rfl⟩))
  exact ⟨fun p hp => (heq p hp).1, fun p hp => (heq p hp).2.1,
    fun p hp => (heq p hp).2.2⟩


/-- Graph node GT-CONT-RM, interior inclusion:
maximality of the mixed development absorbs the rectangle development on
the open rectangle. The two outer closed edges require the source's top
and left strip extensions and are not asserted here. -/
theorem gtContRM_interior {k : ℕ} {Λ u₁ u₂ ξ₁ ξ₂ uM uS XM : ℝ}
    (hu : uM < uS) (hv : uS < XM)
    {a : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment k Λ (Geom.kM uM uS XM)
      (Geom.dataM uM uS XM) centerLine a Ωd rd φd)
    (hmax : IsMaximalBackwardDevelopment d)
    (hR : Geom.kR u₁ u₂ ξ₁ ξ₂ ⊆ Geom.kM uM uS XM \ centerLine)
    (hdata : Geom.dataR u₁ u₂ ξ₁ ξ₂ ⊆ d.domain)
    (e : BackwardDevelopment k Λ (Geom.kR u₁ u₂ ξ₁ ξ₂)
      (Geom.dataR u₁ u₂ ξ₁ ξ₂) ∅ a d.lapse d.radius d.scalar) :
    e.domain ∩ (Ioo u₁ u₂ ×ˢ Ioo ξ₁ ξ₂) ⊆ d.domain := by
  classical
  let Q := e.domain ∩ (Ioo u₁ u₂ ×ˢ Ioo ξ₁ ξ₂)
  let E := d.domain ∪ Q
  have hQR : Q ⊆ Geom.kR u₁ u₂ ξ₁ ξ₂ := fun p hp => e.sub hp.1
  have hQK : Q ⊆ Geom.kM uM uS XM := fun p hp => (hR (hQR hp)).1
  obtain ⟨Oe,hOe,heO⟩ := e.relativeOpen
  have hQopen : IsOpen Q := by
    have hh : Q = Oe ∩ (Ioo u₁ u₂ ×ˢ Ioo ξ₁ ξ₂) := by
      ext p
      constructor
      · intro hp
        exact ⟨(heO ▸ hp.1).1,hp.2⟩
      · rintro ⟨hpO,hp⟩
        exact ⟨heO ▸ ⟨hpO,⟨⟨hp.1.1.le,hp.1.2.le⟩,hp.2.1.le,hp.2.2.le⟩⟩,hp⟩
    rw [hh]
    exact hOe.inter (isOpen_Ioo.prod isOpen_Ioo)
  obtain ⟨Od,hOd,hdO⟩ := d.relativeOpen
  have hEK : E ⊆ Geom.kM uM uS XM := fun p hp => hp.elim (fun hh => d.sub hh) (fun hh => hQK hh)
  have hEO : E = (Od ∪ Q) ∩ Geom.kM uM uS XM := by
    ext p
    constructor
    · intro hp
      exact ⟨hp.elim (fun hh => Or.inl ((hdO ▸ hh).1)) Or.inr,hEK hp⟩
    · rintro ⟨hp,hpK⟩
      exact hp.elim (fun hh => Or.inl (hdO ▸ ⟨hh,hpK⟩)) Or.inr
  let Ω := fun p => if p ∈ d.domain then d.lapse p else e.lapse p
  let r := fun p => if p ∈ d.domain then d.radius p else e.radius p
  let φ := fun p => if p ∈ d.domain then d.scalar p else e.scalar p
  have heq := gtContRM_agreement d hR hdata e
  have heD : EqOn Ω d.lapse d.domain ∧ EqOn r d.radius d.domain ∧
      EqOn φ d.scalar d.domain := by
    exact ⟨fun p hp => ite_eq_left hp,fun p hp => ite_eq_left hp,fun p hp => ite_eq_left hp⟩
  have heE : EqOn Ω e.lapse e.domain ∧ EqOn r e.radius e.domain ∧
      EqOn φ e.scalar e.domain := by
    have hh (p : ℝ × ℝ) (hp : p ∈ e.domain) :
        Ω p = e.lapse p ∧ r p = e.radius p ∧ φ p = e.scalar p := by
      by_cases hd : p ∈ d.domain
      · simpa only [Ω,r,φ,ite_eq_left hd] using
          And.intro (heq.1 ⟨hd,hp⟩) (And.intro (heq.2.1 ⟨hd,hp⟩) (heq.2.2 ⟨hd,hp⟩))
      · simp only [Ω,r,φ,ite_eq_right hd,and_self]
    exact ⟨fun p hp => (hh p hp).1,fun p hp => (hh p hp).2.1,fun p hp => (hh p hp).2.2⟩
  have hsol : IsDoubleNullSolution k Λ E Ω r φ := by
    have hUE : UniqueDiffOn ℝ E := by
      rw [hEO,inter_comm]
      exact (gtContU_uniqueDiff_kM hu hv).inter (hOd.union hQopen)
    apply doubleNullSolution_of_local_models d.solution.1 hUE
    intro p hp
    rcases hp with hp | hp
    · refine ⟨d.domain,d.lapse,d.radius,d.scalar,hp,d.solution,?_,heD⟩
      filter_upwards [hOd.mem_nhds ((hdO ▸ hp).1)] with q hq
      exact propext ⟨Or.inl,fun hqE => hdO ▸ ⟨hq,hEK hqE⟩⟩
    · refine ⟨e.domain,e.lapse,e.radius,e.scalar,hp.1,e.solution,?_,heE⟩
      filter_upwards [hQopen.mem_nhds hp] with q hq
      exact propext ⟨fun _ => Or.inr hq,fun _ => hq.1⟩
  have hpast : Geom.IsBPast (Geom.kM uM uS XM) E := by
    refine ⟨hEK,?_⟩
    intro p hp q hq hqp
    rcases hp with hp | hp
    · exact Or.inl (d.past.2 p hp q hq hqp)
    · by_cases hqu : u₂ ≤ q.1
      · have hpt : (u₂,max ξ₁ q.2) ∈ Geom.dataR u₁ u₂ ξ₁ ξ₂ := by
          left
          refine ⟨rfl,le_max_left _ _,max_le ?_ ?_⟩
          · exact hp.2.2.1.le.trans hp.2.2.2.le
          · exact hqp.2.trans hp.2.2.2.le
        exact Or.inl (d.past.2 _ (hdata hpt) q hq ⟨hqu,le_max_right _ _⟩)
      by_cases hqv : q.2 ≤ ξ₁
      · have hpt : (q.1,ξ₁) ∈ Geom.dataR u₁ u₂ ξ₁ ξ₂ :=
          Or.inr ⟨⟨hp.2.1.1.le.trans hqp.1,le_of_not_ge hqu⟩,rfl⟩
        exact Or.inl (d.past.2 _ (hdata hpt) q hq ⟨le_rfl,hqv⟩)
      have hqint : q ∈ Ioo u₁ u₂ ×ˢ Ioo ξ₁ ξ₂ :=
        ⟨⟨hp.2.1.1.trans_le hqp.1,lt_of_not_ge hqu⟩,
          lt_of_not_ge hqv,hqp.2.trans_lt hp.2.2.2⟩
      have hqR : q ∈ Geom.kR u₁ u₂ ξ₁ ξ₂ :=
        ⟨⟨hqint.1.1.le,hqint.1.2.le⟩,hqint.2.1.le,hqint.2.2.le⟩
      exact Or.inr ⟨e.past.2 p hp.1 q hqR hqp,hqint⟩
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
    · rw [heE.2.1 hp.1]
      exact e.positive p hp.1 (by simp)
  have hcentre : ∀ p ∈ E ∩ centerLine, r p = 0 ∧
      partialV E r p = 1/2 ∧ Ω p = 1 ∧ φ p = a p.1 := by
    intro p hp
    have hpd : p ∈ d.domain := hp.1.elim id (fun hpQ => False.elim ((hR (hQR hpQ)).2 hp.2))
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
    ⟨E,Ω,r,φ,hEK,⟨Od ∪ Q,hOd.union hQopen,hEO⟩,hpast,
      fun _ hp => Or.inl (d.contains hp),hsol,hdataE,hpositive,hcentre⟩
  have hfeq : f.domain = d.domain := hmax f (fun _ hp => Or.inl hp)
    heD.1.symm heD.2.1.symm heD.2.2.symm
  intro p hp
  exact hfeq ▸ (show p ∈ f.domain from Or.inr hp)

end CriticalCollapse.C3xCont212
