module

public import CriticalCollapse.Proofs.C3Gauge.Normalized

@[expose] public section

namespace CriticalCollapse.C3Gauge

open Set CentreExt DoubleNull Gt05b GAb1

/--: the centre-normalizing primitive with the source
additive convention f(a)=a, rather than the model gauge convention g(a)=0. -/
noncomputable def loc4GaugeMap (D : Set (ℝ × ℝ)) (r : ℝ × ℝ → ℝ) (a t : ℝ) : ℝ :=
  a + centreGauge D r a t

/-- Graph node LOC4-GAUGE: the source-normalized
primitive f(a)=a is a C³ interval diffeomorphism with f′=2a>0. -/
theorem loc4Gauge_diffeomorphism {Λ a b : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hab : a < b) (hs : IsDoubleNullSolution 2 Λ (centreTriangle a b) Ω r φ)
    (hc : HasRegularCentreOn Λ (centreTriangle a b) centerLine Ω r) :
    let D := centreTriangle a b
    let f := loc4GaugeMap D r a
    IsIncrDiffeoOn 3 f (Function.invFunOn f (Icc a b)) (Icc a b) (f '' Icc a b) ∧
    f a = a ∧
    (∀ t ∈ Icc a b, derivWithin f (Icc a b) t = 2 * partialV D r (t,t)) ∧
    ∀ t ∈ Icc a b, 0 < derivWithin f (Icc a b) t := by
  dsimp only
  let D := centreTriangle a b
  let f := loc4GaugeMap D r a
  have hnt : (Icc a b).Nontrivial := ⟨a,⟨le_rfl,hab.le⟩,b,⟨hab.le,le_rfl⟩,hab.ne⟩
  have hp := gt34_centreIdentities_on_interval hs (fun _ hp => hp.2.1) hc
    ordConnected_Icc hnt (fun _ ht => ⟨ht.1,le_rfl,ht.2⟩)
  have hg := gt34_backGauge (k := 2) hab hs.2.1 hs.2.2.2.1
    (fun _ ht => ⟨ht.1,le_rfl,ht.2⟩) (fun t ht => (hp t ht).1)
  have hd : ∀ t ∈ Icc a b, derivWithin f (Icc a b) t = 2 * partialV D r (t,t) := by
    intro t ht
    exact ((hg.2.2.1 t ht).const_add a).derivWithin (uniqueDiffOn_Icc hab t ht)
  have hpos : ∀ t ∈ Icc a b, 0 < derivWithin f (Icc a b) t := by
    intro t ht
    rw [hd t ht]
    exact mul_pos (by norm_num) (hp t ht).1
  refine ⟨Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos ordConnected_Icc hnt
    (contDiffOn_const.add hg.2.1.contDiffOn) (by norm_num) hpos, ?_, hd, hpos⟩
  simp [loc4GaugeMap,centreGauge]

/-- Graph node LOC4-GAUGE: diagonal reparametrization
by the source primitive transports the frozen C² solution and regular centre,
normalizes the outgoing radius derivative to one half and the lapse to one. -/
theorem loc4Gauge_transport {Λ a b : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hab : a < b) (hs : IsDoubleNullSolution 2 Λ (centreTriangle a b) Ω r φ)
    (hc : HasRegularCentreOn Λ (centreTriangle a b) centerLine Ω r) :
    let D := centreTriangle a b
    let f := loc4GaugeMap D r a
    let fi := Function.invFunOn f (Icc a b)
    let Db := (fun p : ℝ × ℝ => (f p.1,f p.2)) '' D
    let rb := fun p : ℝ × ℝ => r (fi p.1,fi p.2)
    let φb := fun p : ℝ × ℝ => φ (fi p.1,fi p.2)
    let Ωb := fun p : ℝ × ℝ => Ω (fi p.1,fi p.2) /
      (derivWithin f (Icc a b) (fi p.1) * derivWithin f (Icc a b) (fi p.2))
    IsIncrDiffeoOn 3 f fi (Icc a b) (f '' Icc a b) ∧ f a = a ∧ a < f b ∧
    (∀ t ∈ Icc a b, derivWithin f (Icc a b) t = 2 * partialV D r (t,t)) ∧
    (∀ t ∈ Icc a b, 0 < derivWithin f (Icc a b) t) ∧
    Db = centreTriangle a (f b) ∧
    IsDoubleNullSolution 2 Λ Db Ωb rb φb ∧
    HasRegularCentreOn Λ Db centerLine Ωb rb ∧
    ∀ t ∈ Icc a (f b), partialV Db rb (t,t) = 1/2 ∧ Ωb (t,t) = 1 := by
  dsimp only
  let D := centreTriangle a b
  let f := loc4GaugeMap D r a
  let fi := Function.invFunOn f (Icc a b)
  let Db := (fun p : ℝ × ℝ => (f p.1,f p.2)) '' D
  let rb := fun p : ℝ × ℝ => r (fi p.1,fi p.2)
  let φb := fun p : ℝ × ℝ => φ (fi p.1,fi p.2)
  let Ωb := fun p : ℝ × ℝ => Ω (fi p.1,fi p.2) /
    (derivWithin f (Icc a b) (fi p.1) * derivWithin f (Icc a b) (fi p.2))
  obtain ⟨hdif,hfa,hder,hpos⟩ := loc4Gauge_diffeomorphism hab hs hc
  change IsIncrDiffeoOn 3 f fi (Icc a b) (f '' Icc a b) at hdif
  change f a = a at hfa
  change ∀ t ∈ Icc a b, derivWithin f (Icc a b) t = 2 * partialV D r (t,t) at hder
  change ∀ t ∈ Icc a b, 0 < derivWithin f (Icc a b) t at hpos
  have hfb : a < f b := by
    simpa only [hfa] using hdif.strictMonoOn ⟨le_rfl,hab.le⟩ ⟨hab.le,le_rfl⟩ hab
  have hbox : D ⊆ Icc a b ×ˢ Icc a b := fun p hp =>
    ⟨⟨hp.1,hp.2.1.trans hp.2.2⟩,⟨hp.1.trans hp.2.1,hp.2.2⟩⟩
  have R : IsNullReparam 3 f fi f fi (Icc a b) (f '' Icc a b)
      (Icc a b) (f '' Icc a b) D Db := ⟨hdif,hdif,hbox,rfl⟩
  have hr : ∀ p ∈ D, rb (f p.1,f p.2) = r p := by
    intro p hp; dsimp [rb]
    rw [hdif.leftInvOn (hbox hp).1,hdif.leftInvOn (hbox hp).2]
  have hφ : ∀ p ∈ D, φb (f p.1,f p.2) = φ p := by
    intro p hp; dsimp [φb]
    rw [hdif.leftInvOn (hbox hp).1,hdif.leftInvOn (hbox hp).2]
  have hΩ : ∀ p ∈ D, Ωb (f p.1,f p.2) =
      Ω p / (derivWithin f (Icc a b) p.1 * derivWithin f (Icc a b) p.2) := by
    intro p hp; dsimp [Ωb]
    rw [hdif.leftInvOn (hbox hp).1,hdif.leftInvOn (hbox hp).2]
  have hnew := (isDoubleNullSolution_reparam_iff R hr hφ hΩ).mpr hs
  have hRC := diagonal_regularCentre R hr hφ hΩ hs hc
  have htri : Db = centreTriangle a (f b) := by
    simpa only [hfa] using diagonalImage_triangle hab hdif
  have him : f '' Icc a b = Icc a (f b) := by
    simpa only [hfa] using hdif.contDiffOn.continuousOn.image_Icc_of_monotoneOn hab.le hdif.strictMonoOn.monotoneOn
  refine ⟨hdif,hfa,hfb,hder,hpos,htri,hnew,hRC,?_⟩
  intro t ht
  change t ∈ Icc a (f b) at ht
  change partialV Db rb (t,t) = 1/2 ∧ Ωb (t,t) = 1
  obtain ⟨s,hsI,rfl⟩ := him.symm ▸ ht
  have hp : (s,s) ∈ D := ⟨hsI.1,le_rfl,hsI.2⟩
  have hcp := gt34_centreIdentities_on_interval hs (fun _ hp => hp.2.1) hc
    ordConnected_Icc hdif.nontrivial (fun _ ht => ⟨ht.1,le_rfl,ht.2⟩) s hsI
  change 0 < partialV D r (s,s) ∧ Ω (s,s) = 4 * partialV D r (s,s) ^ 2 at hcp
  constructor
  · have hv := (partials_r_of_reparam R (by norm_num) hs.2.1
      (hs.2.2.2.1.of_le (by norm_num)) hr hp).2
    rw [hv,hdif.derivWithin_inv_eq (by norm_num) (hdif.mapsTo hsI),hdif.leftInvOn hsI,hder s hsI]
    field_simp [hcp.1.ne']
  · rw [hΩ (s,s) hp,hder s hsI,hcp.2]
    field_simp [hcp.1.ne']
    ring

/-- Graph node LOC4-GAUGE: if the input is already
centre-normalized, the source-normalized primitive is the identity on its interval. -/
theorem loc4Gauge_eq_id {a b : ℝ} {r : ℝ × ℝ → ℝ}
    (hn : ∀ t ∈ Icc a b, partialV (centreTriangle a b) r (t,t) = 1/2) :
    ∀ t ∈ Icc a b, loc4GaugeMap (centreTriangle a b) r a t = t := by
  intro t ht
  have he : (∫ s in a..t, 2 * partialV (centreTriangle a b) r (s,s)) =
      ∫ s in a..t, (1 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    change 2 * partialV (centreTriangle a b) r (s,s) = 1
    rw [hn s ⟨hs.1,hs.2.trans ht.2⟩]
    norm_num
  unfold loc4GaugeMap centreGauge
  rw [he,intervalIntegral.integral_const]
  simp only [smul_eq_mul,mul_one]
  ring

end CriticalCollapse.C3Gauge
