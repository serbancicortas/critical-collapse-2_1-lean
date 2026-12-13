module

public import CriticalCollapse.Proofs.C3Gauge.Local
public import CriticalCollapse.Proofs.C3Gauge.Restrictions

@[expose] public section

namespace CriticalCollapse.C3Gauge

open Set CentreExt DoubleNull Gt05b

/-- Graph node LOC4-GAUGE: vanishing of the two null
partials means the complete within-domain differential vanishes. -/
lemma loc4Gauge_zeroDifferential {D : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hu : partialU D F p = 0) (hv : partialV D F p = 0) :
    fderivWithin ℝ F D p = 0 := by
  apply ContinuousLinearMap.ext
  intro q
  change fderivWithin ℝ F D p q = 0
  rw [clm_apply_pair]
  change q.1 * partialU D F p + q.2 * partialV D F p = 0
  rw [hu,hv]
  ring

/-- Graph node LOC4-GAUGE: the diagonal change
ũ=f(u), ṽ=f(v), f(a)=a, f′=2∂ᵥr on Γ, has every asserted regularity,
field-transformation, centre-jet and uniqueness-class restriction property.
The source cosmological-constant setting is. -/
theorem loc4Gauge {Λ a b : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hab : a < b)
    (hs : IsDoubleNullSolution 2 Λ (centreTriangle a b) Ω r φ)
    (hc : HasRegularCentreOn Λ (centreTriangle a b) centerLine Ω r) :
    let D := centreTriangle a b
    let f := loc4GaugeMap D r a
    let fi := Function.invFunOn f (Icc a b)
    let Db := (fun p : ℝ × ℝ => (f p.1,f p.2)) '' D
    let rb := fun p : ℝ × ℝ => r (fi p.1,fi p.2)
    let φb := fun p : ℝ × ℝ => φ (fi p.1,fi p.2)
    let Ωb := fun p : ℝ × ℝ => Ω (fi p.1,fi p.2) /
      (derivWithin f (Icc a b) (fi p.1) * derivWithin f (Icc a b) (fi p.2))
    let ωb := fun p => Real.log (Ωb p)
    ContDiffOn ℝ 3 f (Icc a b) ∧
    IsIncrDiffeoOn 3 f fi (Icc a b) (f '' Icc a b) ∧ f a = a ∧
    (∀ t ∈ Icc a b, derivWithin f (Icc a b) t = 2 * partialV D r (t,t) ∧
      0 < derivWithin f (Icc a b) t) ∧
    Db = centreTriangle a (f b) ∧
    IsDoubleNullSolution 2 Λ Db Ωb rb φb ∧
    HasRegularCentreOn Λ Db centerLine Ωb rb ∧
    ContDiffOn ℝ 3 rb Db ∧ ContDiffOn ℝ 2 φb Db ∧ ContDiffOn ℝ 2 ωb Db ∧
    (∀ p ∈ D, rb (f p.1,f p.2) = r p ∧ φb (f p.1,f p.2) = φ p ∧
      Ωb (f p.1,f p.2) = Ω p / (derivWithin f (Icc a b) p.1 * derivWithin f (Icc a b) p.2) ∧
      ωb (f p.1,f p.2) = Real.log (Ω p) - Real.log (derivWithin f (Icc a b) p.1) -
        Real.log (derivWithin f (Icc a b) p.2)) ∧
    (∀ t ∈ Icc a (f b), partialV Db rb (t,t) = 1/2 ∧ Ωb (t,t) = 1 ∧
      fderivWithin ℝ Ωb Db (t,t) = 0 ∧ partialU Db Ωb (t,t) = 0 ∧ partialV Db Ωb (t,t) = 0 ∧
      partialRho Db φb (t,t) = 0 ∧ partialRho Db rb (t,t) = 1) ∧
    ∀ c δ : ℝ, 0 < δ → centreTriangle c (c+δ) ⊆ Db →
      ContDiffOn ℝ 2 (fun t => φb (t,t)) (Icc c (c+δ)) ∧
      (pullbackRhoT rb,(fun q => Real.log (pullbackRhoT Ωb q)),pullbackRhoT φb) ∈
        Loc4.classUJ Λ (fun t => φb (t,t)) c δ := by
  dsimp only
  let D := centreTriangle a b
  let f := loc4GaugeMap D r a
  let fi := Function.invFunOn f (Icc a b)
  let Db := (fun p : ℝ × ℝ => (f p.1,f p.2)) '' D
  let rb := fun p : ℝ × ℝ => r (fi p.1,fi p.2)
  let φb := fun p : ℝ × ℝ => φ (fi p.1,fi p.2)
  let Ωb := fun p : ℝ × ℝ => Ω (fi p.1,fi p.2) /
    (derivWithin f (Icc a b) (fi p.1) * derivWithin f (Icc a b) (fi p.2))
  let ωb := fun p => Real.log (Ωb p)
  obtain ⟨hdif,hfa,hfb,hder,hpos,htri,hnew,hRC,hnorm⟩ := loc4Gauge_transport hab hs hc
  change IsIncrDiffeoOn 3 f fi (Icc a b) (f '' Icc a b) at hdif
  change f a = a at hfa
  change a < f b at hfb
  change ∀ t ∈ Icc a b, derivWithin f (Icc a b) t = 2 * partialV D r (t,t) at hder
  change ∀ t ∈ Icc a b, 0 < derivWithin f (Icc a b) t at hpos
  change Db = centreTriangle a (f b) at htri
  change IsDoubleNullSolution 2 Λ Db Ωb rb φb at hnew
  change HasRegularCentreOn Λ Db centerLine Ωb rb at hRC
  change ∀ t ∈ Icc a (f b), partialV Db rb (t,t) = 1/2 ∧ Ωb (t,t) = 1 at hnorm
  have hnew' : IsDoubleNullSolution 2 Λ (centreTriangle a (f b)) Ωb rb φb := by
    simpa only [← htri] using hnew
  have hRC' : HasRegularCentreOn Λ (centreTriangle a (f b)) centerLine Ωb rb := by
    simpa only [← htri] using hRC
  have hnorm' : ∀ t ∈ Icc a (f b), partialV (centreTriangle a (f b)) rb (t,t) = 1/2 := by
    simpa only [← htri] using fun t ht => (hnorm t ht).1
  have hlapse : ∀ t ∈ Icc a (f b), Ωb (t,t) = 1 := fun t ht => (hnorm t ht).2
  have hj := loc4Gauge_normalizedJets hfb hnew' hRC' hlapse
  have hbox : D ⊆ Icc a b ×ˢ Icc a b := fun p hp =>
    ⟨⟨hp.1,hp.2.1.trans hp.2.2⟩,⟨hp.1.trans hp.2.1,hp.2.2⟩⟩
  have hlog : ContDiffOn ℝ 2 ωb Db := hnew.2.2.1.log
    (fun p hp => (hnew.2.2.2.2.2.1 p hp).ne')
  refine ⟨hdif.contDiffOn,hdif,hfa,fun t ht => ⟨hder t ht,hpos t ht⟩,
    htri,hnew,hRC,hnew.2.2.2.1,hnew.2.2.2.2.1,hlog,?_,?_,?_⟩
  · intro p hp
    have hi1 := hdif.leftInvOn (hbox hp).1
    have hi2 := hdif.leftInvOn (hbox hp).2
    have hr : rb (f p.1,f p.2) = r p := by dsimp [rb]; rw [hi1,hi2]
    have hφ : φb (f p.1,f p.2) = φ p := by dsimp [φb]; rw [hi1,hi2]
    have hΩ : Ωb (f p.1,f p.2) = Ω p /
        (derivWithin f (Icc a b) p.1 * derivWithin f (Icc a b) p.2) := by
      dsimp [Ωb]; rw [hi1,hi2]
    refine ⟨hr,hφ,hΩ,?_⟩
    change Real.log (Ωb (f p.1,f p.2)) = _
    rw [hΩ,Real.log_div (hs.2.2.2.2.2.1 p hp).ne'
      (mul_ne_zero (hpos p.1 (hbox hp).1).ne' (hpos p.2 (hbox hp).2).ne'),
      Real.log_mul (hpos p.1 (hbox hp).1).ne' (hpos p.2 (hbox hp).2).ne']
    ring
  · intro t ht
    have hp : (t,t) ∈ centreTriangle a (f b) := ⟨ht.1,le_rfl,ht.2⟩
    have hseg : BPIds2.HasCentreSegments (centreTriangle a (f b)) := by
      simpa using BPIds2.gt04_segments_inter_centreTriangle hfb isOpen_univ
    have hrc := gt34_regularCentre_of_solution hnew' (fun _ hp => hp.2.1) hseg hRC'
    have hfirst := BPIds2.gt04_centre_firstOrder hrc hp
    have hjt := hj t ht
    have hu : partialU Db Ωb (t,t) = 0 := by simpa only [htri] using hjt.1
    have hv : partialV Db Ωb (t,t) = 0 := by simpa only [htri] using hjt.2.1
    refine ⟨(hnorm t ht).1,(hnorm t ht).2,loc4Gauge_zeroDifferential hu hv,hu,hv,?_,?_⟩
    · change partialV Db φb (t,t) - partialU Db φb (t,t) = 0
      simp only [htri,hjt.2.2,sub_self]
    · change partialV Db rb (t,t) - partialU Db rb (t,t) = 1
      rw [htri,hfirst.1,hnorm' t ht]
      norm_num
  · intro c δ hδ hsub
    exact loc4Gauge_allRestrictions hΛ hnew' hRC' hnorm' hlapse c δ hδ (htri ▸ hsub)

end CriticalCollapse.C3Gauge
