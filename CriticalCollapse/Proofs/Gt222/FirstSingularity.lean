module

public import CriticalCollapse.Proofs.Gt214.Rectangle
public import CriticalCollapse.Proofs.Geom.FirstSingular

@[expose] public section
namespace CriticalCollapse.Gt222
open Set

/-- Graph node GT-24: every punctured
past rectangle at a first singularity is contained in the development.
This uses the landed first-singularity carrier. -/
theorem gt24_puncturedRectangle_subset {rIn : ℝ} {D : Set (ℝ × ℝ)}
    {p q : ℝ × ℝ} (hp : Geom.IsFirstSingularPoint rIn D p) :
    (((Icc q.1 p.1 ×ˢ Icc q.2 p.2) ∩ domainOfDependence rIn) \ {p}) ⊆ D := by
  intro x hx
  exact hp.2 ⟨⟨hx.1.2, hx.1.1.1.2, hx.1.1.2.2⟩, hx.2⟩

/-- Graph node GT-24, small-radius form:
for each strict past corner q and each positive epsilon there is a point
of the requested punctured rectangle whose radius is less than epsilon.
The standing assumption Lambda < 0 is.
The proof applies GT-23 on a smaller off-centre rectangle, so q need not
belong to T and the singular point may lie on the incoming boundary. -/
theorem gt24_smallRadius {k : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hmax : IsMaximalDevelopment k Λ rIn φd D Ω r φ) (hΛ : Λ < 0)
    {p q : ℝ × ℝ} (hp : Geom.IsFirstSingularPoint rIn D p)
    (hoff : p.1 < p.2) (hu : q.1 < p.1) (hv : q.2 < p.2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ (((Icc q.1 p.1 ×ˢ Icc q.2 p.2) ∩ domainOfDependence rIn) \ {p}),
      r x < ε := by
  classical
  have hpT := hp.1.1
  have hpD := hp.1.2
  have hup : 0 < p.1 := by
    by_contra hn
    have he : p.1 = 0 := le_antisymm (le_of_not_gt hn) hpT.1
    exact hpD (hmax.1.2.2.2.2.1 ⟨he, hpT.1.trans hpT.2.1, hpT.2.2⟩)
  let a := max 0 q.1
  let b := max q.2 ((p.1 + p.2) / 2)
  have ha : a < p.1 := max_lt hup hu
  have hqa : q.1 ≤ a := le_max_right _ _
  have ha0 : 0 ≤ a := le_max_left _ _
  have hb : b < p.2 := max_lt hv (by linarith)
  have hqb : q.2 ≤ b := le_max_left _ _
  have hpb : p.1 < b := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hRT : Icc a p.1 ×ˢ Icc b p.2 ⊆ domainOfDependence rIn := by
    intro x hx
    exact ⟨ha0.trans hx.1.1, (hx.1.2.trans hpb.le).trans hx.2.1,
      hx.2.2.trans hpT.2.2⟩
  have hL : {a} ×ˢ Icc b p.2 ⊆ D := by
    intro x hx
    have hxa : x.1 = a := hx.1
    have hxR : x ∈ Icc a p.1 ×ˢ Icc b p.2 := by
      exact ⟨⟨hxa.ge, hxa.le.trans ha.le⟩, hx.2⟩
    apply hp.2
    refine ⟨⟨hRT hxR, hxR.1.2, hxR.2.2⟩, ?_⟩
    intro he
    have he' : x = p := he
    have hh : x.1 = p.1 := congrArg Prod.fst he'
    exact ha.ne (hxa.symm.trans hh)
  have hB : Icc a p.1 ×ˢ {b} ⊆ D := by
    intro x hx
    have hxb : x.2 = b := hx.2
    have hxR : x ∈ Icc a p.1 ×ˢ Icc b p.2 := by
      exact ⟨hx.1, ⟨hxb.ge, hxb.le.trans hb.le⟩⟩
    apply hp.2
    refine ⟨⟨hRT hxR, hxR.1.2, hxR.2.2⟩, ?_⟩
    intro he
    have he' : x = p := he
    have hh : x.2 = p.2 := congrArg Prod.snd he'
    exact hb.ne (hxb.symm.trans hh)
  by_contra hn
  have hlower : ∀ x ∈ (Icc a p.1 ×ˢ Icc b p.2) ∩ D, ε ≤ r x := by
    intro x hx
    apply le_of_not_gt
    intro hr
    apply hn
    refine ⟨x, ⟨⟨⟨⟨hqa.trans hx.1.1.1, hx.1.1.2⟩,
      ⟨hqb.trans hx.1.2.1, hx.1.2.2⟩⟩, hRT hx.1⟩, ?_⟩, hr⟩
    intro he
    have he' : x = p := he
    exact hpD (he' ▸ hx.2)
  have hne : (r '' ((Icc a p.1 ×ˢ Icc b p.2) ∩ D)).Nonempty := by
    refine ⟨r (a,b), (a,b), ⟨?_, ?_⟩, rfl⟩
    · exact ⟨⟨le_rfl, ha.le⟩, le_rfl, hb.le⟩
    · exact hL ⟨rfl, le_rfl, hb.le⟩
  have hgap : 0 < sInf (r '' ((Icc a p.1 ×ˢ Icc b p.2) ∩ D)) := by
    apply hε.trans_le
    apply le_csInf hne
    rintro y ⟨x, hx, rfl⟩
    exact hlower x hx
  have hfull := (Gt214.gt23 hmax hΛ hRT hL hB hgap).1
  exact hpD (hfull ⟨⟨ha.le, le_rfl⟩, hb.le, le_rfl⟩)

/-- Graph node GT-24: at a first
singularity p off Gamma, the infimum of r on every closed past rectangle
intersected with T and with p removed equals zero. No restriction on q
beyond its two strict past-coordinate inequalities is imposed. This
includes p on the incoming boundary v = 2 rIn. -/
theorem gt24 {k : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hmax : IsMaximalDevelopment k Λ rIn φd D Ω r φ) (hΛ : Λ < 0)
    {p q : ℝ × ℝ} (hp : Geom.IsFirstSingularPoint rIn D p)
    (hoff : p.1 < p.2) (hu : q.1 < p.1) (hv : q.2 < p.2) :
    sInf (r '' (((Icc q.1 p.1 ×ˢ Icc q.2 p.2) ∩ domainOfDependence rIn) \ {p})) = 0 := by
  have hsub := gt24_puncturedRectangle_subset (q := q) hp
  have hnonneg : ∀ y ∈ r ''
      (((Icc q.1 p.1 ×ˢ Icc q.2 p.2) ∩ domainOfDependence rIn) \ {p}), 0 ≤ y := by
    rintro y ⟨x, hx, rfl⟩
    exact (hmax.1.2.2.2.2.2.2.1 x (hsub hx)).1
  have hbdd : BddBelow (r ''
      (((Icc q.1 p.1 ×ˢ Icc q.2 p.2) ∩ domainOfDependence rIn) \ {p})) :=
    ⟨0, hnonneg⟩
  have hne : (r ''
      (((Icc q.1 p.1 ×ˢ Icc q.2 p.2) ∩ domainOfDependence rIn) \ {p})).Nonempty := by
    obtain ⟨x, hx, -⟩ := gt24_smallRadius hmax hΛ hp hoff hu hv (show (0 : ℝ) < 1 by norm_num)
    exact ⟨r x, x, hx, rfl⟩
  apply le_antisymm
  · by_contra hn
    have hpos := lt_of_not_ge hn
    obtain ⟨x, hx, hr⟩ := gt24_smallRadius hmax hΛ hp hoff hu hv hpos
    exact (not_lt_of_ge (csInf_le hbdd ⟨x, hx, rfl⟩)) hr
  · exact le_csInf hne hnonneg

end CriticalCollapse.Gt222
