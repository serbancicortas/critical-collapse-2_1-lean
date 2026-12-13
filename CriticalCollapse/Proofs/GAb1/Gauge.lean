module

public import CriticalCollapse.Proofs.Gt05b.GaugeEquivalence

@[expose] public section

namespace CriticalCollapse.GAb1

open Set CentreExt DoubleNull Gt05b

/-- Graph node GT-CT-G: an increasing
interval gauge maps a closed centre triangle onto the triangle of its endpoints. -/
lemma diagonalImage_triangle {m : ℕ} {a b : ℝ} {g gi : ℝ → ℝ}
    (hab : a < b) (hg : IsIncrDiffeoOn m g gi (Icc a b) (g '' Icc a b)) :
    (fun p : ℝ × ℝ => (g p.1, g p.2)) '' centreTriangle a b =
      centreTriangle (g a) (g b) := by
  have him := hg.contDiffOn.continuousOn.image_Icc_of_monotoneOn hab.le
    hg.strictMonoOn.monotoneOn
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hq1 : q.1 ∈ Icc a b := ⟨hq.1, hq.2.1.trans hq.2.2⟩
    have hq2 : q.2 ∈ Icc a b := ⟨hq.1.trans hq.2.1, hq.2.2⟩
    exact ⟨hg.strictMonoOn.monotoneOn ⟨le_rfl, hab.le⟩ hq1 hq.1,
      hg.strictMonoOn.monotoneOn hq1 hq2 hq.2.1,
      hg.strictMonoOn.monotoneOn hq2 ⟨hab.le, le_rfl⟩ hq.2.2⟩
  · intro hp
    obtain ⟨u, hu, heu⟩ := him.symm ▸ (show p.1 ∈ Icc (g a) (g b) from
      ⟨hp.1, hp.2.1.trans hp.2.2⟩)
    obtain ⟨v, hv, hev⟩ := him.symm ▸ (show p.2 ∈ Icc (g a) (g b) from
      ⟨hp.1.trans hp.2.1, hp.2.2⟩)
    refine ⟨(u, v), ⟨hu.1, ?_, hv.2⟩, ?_⟩
    · exact (hg.strictMonoOn.le_iff_le hu hv).mp (by simpa [heu, hev] using hp.2.1)
    · exact Prod.ext heu hev

/-- Graph node GT-CT-G: a diagonal
increasing gauge preserves regular centre with the frozen diagonal centre set. -/
lemma diagonal_regularCentre {k : ℕ} {Λ : ℝ} {I : Set ℝ}
    {g gi : ℝ → ℝ} {D Db : Set (ℝ × ℝ)} {Ω r φ Ωb rb φb : ℝ × ℝ → ℝ}
    (R : IsNullReparam (k + 1) g gi g gi I (g '' I) I (g '' I) D Db)
    (hr : ∀ p ∈ D, rb (g p.1, g p.2) = r p)
    (hφ : ∀ p ∈ D, φb (g p.1, g p.2) = φ p)
    (hΩ : ∀ p ∈ D, Ωb (g p.1, g p.2) =
      Ω p / (derivWithin g I p.1 * derivWithin g I p.2))
    (hsol : IsDoubleNullSolution k Λ D Ω r φ)
    (hRC : HasRegularCentreOn Λ D centerLine Ω r) :
    HasRegularCentreOn Λ Db centerLine Ωb rb := by
  have hdiag : ∀ p ∈ D, (g p.1, g p.2) ∈ centerLine ↔ p ∈ centerLine := by
    intro p hp
    exact R.hf.strictMonoOn.injOn.eq_iff (R.sub hp).1 (R.sub hp).2
  have hm := fun {p} (hp : p ∈ D) =>
    (hawkingMass_sign_reparam R hr hφ hΩ hsol hp).1
  have hpre : ∀ p ∈ Db, ∃ q ∈ D, (g q.1, g q.2) = p := by
    intro p hp
    rwa [R.image] at hp
  refine ⟨?_, ?_, ?_⟩
  · rintro p ⟨hp, hc⟩
    obtain ⟨q, hq, rfl⟩ := hpre p hp
    rw [hr q hq]
    exact hRC.1 q ⟨hq, (hdiag q hq).mp hc⟩
  · rintro p ⟨hp, hc⟩
    obtain ⟨q, hq, rfl⟩ := hpre p hp
    rw [hr q hq]
    exact hRC.2.1 q ⟨hq, fun h => hc ((hdiag q hq).mpr h)⟩
  · rintro p ⟨hp, hc⟩
    obtain ⟨q, hq, rfl⟩ := hpre p hp
    rw [hm hq]
    exact hRC.2.2 q ⟨hq, (hdiag q hq).mp hc⟩

/-- Graph node GT-CT-G: the model-gauge
C² RC solution becomes a centre-normalised C² RC solution, with the
prescribed datum composed with the transformed area radius. The constructed
gauge is C³, has g(0)=0 and g'=2∂v r on the centre. -/
theorem gtCtG_modelToCentre {Λ b : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    {φd : ℝ → ℝ} (hb : 0 < b)
    (hsol : IsDoubleNullSolution 2 Λ (centreTriangle 0 b) Ω r φ)
    (hRC : HasRegularCentreOn Λ (centreTriangle 0 b) centerLine Ω r)
    (hrcone : ∀ v ∈ Icc 0 b, r (0, v) = v / 2)
    (hφcone : ∀ v ∈ Icc 0 b, φ (0, v) = φd (v / 2)) :
    let D := centreTriangle 0 b
    let g := centreGauge D r 0
    let gi := Function.invFunOn g (Icc 0 b)
    let Db := (fun p : ℝ × ℝ => (g p.1, g p.2)) '' D
    let rb := fun p : ℝ × ℝ => r (gi p.1, gi p.2)
    let φb := fun p : ℝ × ℝ => φ (gi p.1, gi p.2)
    let Ωb := fun p : ℝ × ℝ => Ω (gi p.1, gi p.2) /
      (derivWithin g (Icc 0 b) (gi p.1) * derivWithin g (Icc 0 b) (gi p.2))
    IsIncrDiffeoOn 3 g gi (Icc 0 b) (g '' Icc 0 b) ∧ g 0 = 0 ∧
    Db = centreTriangle 0 (g b) ∧
    (∀ t ∈ Icc 0 b, derivWithin g (Icc 0 b) t = 2 * partialV D r (t, t)) ∧
    IsDoubleNullSolution 2 Λ Db Ωb rb φb ∧
    HasRegularCentreOn Λ Db centerLine Ωb rb ∧
    (∀ t ∈ Icc 0 b, partialV Db rb (g t, g t) = 1 / 2 ∧ Ωb (g t, g t) = 1) ∧
    (∀ v ∈ g '' Icc 0 b, φb (0, v) = φd (rb (0, v))) := by
  dsimp only
  let D := centreTriangle 0 b
  let g := centreGauge D r 0
  let gi := Function.invFunOn g (Icc 0 b)
  have hg := gt34_modelToCentreNormalised_centreTriangle hb hsol hRC
  have h0 : g 0 = 0 := by simp [g, centreGauge]
  have hbox : D ⊆ Icc 0 b ×ˢ Icc 0 b := fun p hp =>
    ⟨⟨hp.1, hp.2.1.trans hp.2.2⟩, ⟨hp.1.trans hp.2.1, hp.2.2⟩⟩
  have hdif : IsIncrDiffeoOn 3 g gi (Icc 0 b) (g '' Icc 0 b) := hg.1
  have R : IsNullReparam 3 g gi g gi (Icc 0 b) (g '' Icc 0 b)
      (Icc 0 b) (g '' Icc 0 b) D ((fun p : ℝ × ℝ => (g p.1, g p.2)) '' D) :=
    ⟨hdif, hdif, hbox, rfl⟩
  have hi : ∀ t ∈ Icc 0 b, gi (g t) = t := fun t ht => hdif.leftInvOn ht
  have hi0 : gi 0 = 0 := by simpa only [h0] using hi 0 ⟨le_rfl, hb.le⟩
  refine ⟨hdif, h0, ?_, hg.2.1, hg.2.2.1, ?_, ?_, ?_⟩
  · simpa only [h0] using diagonalImage_triangle hb hdif
  · apply diagonal_regularCentre R (φb := fun p => φ (gi p.1, gi p.2))
      (hsol := hsol) (hRC := hRC)
    · intro p hp
      change r (gi (g p.1), gi (g p.2)) = r p
      rw [hi _ (hbox hp).1, hi _ (hbox hp).2]
    · intro p hp
      change φ (gi (g p.1), gi (g p.2)) = φ p
      rw [hi _ (hbox hp).1, hi _ (hbox hp).2]
    · intro p hp
      change Ω (gi (g p.1), gi (g p.2)) /
        (derivWithin g (Icc 0 b) (gi (g p.1)) *
        derivWithin g (Icc 0 b) (gi (g p.2))) = _
      rw [hi _ (hbox hp).1, hi _ (hbox hp).2]
  · intro t ht
    exact (hg.2.2.2 t ht).2
  · rintro v ⟨t, ht, rfl⟩
    change φ (gi 0, gi (g t)) = φd (r (gi 0, gi (g t)))
    rw [hi0, hi t ht, hφcone t ht, hrcone t ht]

/-- Graph node GT-CT-G: the positive
cone-radius gauge h=2r(0,·) maps the centre-gauge C² RC solution back to
the model gauge, preserving C² and recovering both radius and scalar cone data.
Positivity is stated for the within derivative h′, exactly as in the source. -/
theorem gtCtG_centreToModel {Λ b : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    {φd : ℝ → ℝ} (hb : 0 < b)
    (hsol : IsDoubleNullSolution 2 Λ (centreTriangle 0 b) Ω r φ)
    (hRC : HasRegularCentreOn Λ (centreTriangle 0 b) centerLine Ω r)
    (hpos : ∀ s ∈ Icc 0 b,
      0 < derivWithin (fun t => 2 * r (0, t)) (Icc 0 b) s)
    (hφcone : ∀ v ∈ Icc 0 b, φ (0, v) = φd (r (0, v))) :
    let h := fun s => 2 * r (0, s)
    let hi := Function.invFunOn h (Icc 0 b)
    let D := centreTriangle 0 b
    let Dm := (fun p : ℝ × ℝ => (h p.1, h p.2)) '' D
    let rm := fun p : ℝ × ℝ => r (hi p.1, hi p.2)
    let φm := fun p : ℝ × ℝ => φ (hi p.1, hi p.2)
    let Ωm := fun p : ℝ × ℝ => Ω (hi p.1, hi p.2) /
      (derivWithin h (Icc 0 b) (hi p.1) * derivWithin h (Icc 0 b) (hi p.2))
    IsIncrDiffeoOn 3 h hi (Icc 0 b) (h '' Icc 0 b) ∧ h 0 = 0 ∧
    Dm = centreTriangle 0 (h b) ∧
    IsDoubleNullSolution 2 Λ Dm Ωm rm φm ∧
    HasRegularCentreOn Λ Dm centerLine Ωm rm ∧
    (∀ v ∈ h '' Icc 0 b, rm (0, v) = v / 2 ∧ φm (0, v) = φd (v / 2)) := by
  dsimp only
  let h : ℝ → ℝ := fun s => 2 * r (0, s)
  let hi := Function.invFunOn h (Icc 0 b)
  let D := centreTriangle 0 b
  let Dm := (fun p : ℝ × ℝ => (h p.1, h p.2)) '' D
  let rm := fun p : ℝ × ℝ => r (hi p.1, hi p.2)
  let φm := fun p : ℝ × ℝ => φ (hi p.1, hi p.2)
  let Ωm := fun p : ℝ × ℝ => Ω (hi p.1, hi p.2) /
    (derivWithin h (Icc 0 b) (hi p.1) * derivWithin h (Icc 0 b) (hi p.2))
  have hcd : ContDiffOn ℝ 3 h (Icc 0 b) := contDiffOn_const.mul
    (hsol.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun _ hs => ⟨le_rfl, hs.1, hs.2⟩))
  have hnt : (Icc 0 b).Nontrivial :=
    ⟨0, ⟨le_rfl, hb.le⟩, b, ⟨hb.le, le_rfl⟩, hb.ne⟩
  have hdif : IsIncrDiffeoOn 3 h hi (Icc 0 b) (h '' Icc 0 b) :=
    Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos ordConnected_Icc hnt hcd
      (by norm_num) hpos
  have h0 : h 0 = 0 := by
    have hr0 := hRC.1 (0, 0) ⟨⟨le_rfl, le_rfl, hb.le⟩, rfl⟩
    dsimp [h]; rw [hr0]; ring
  have hbox : D ⊆ Icc 0 b ×ˢ Icc 0 b := fun p hp =>
    ⟨⟨hp.1, hp.2.1.trans hp.2.2⟩, ⟨hp.1.trans hp.2.1, hp.2.2⟩⟩
  have R : IsNullReparam 3 h hi h hi (Icc 0 b) (h '' Icc 0 b)
      (Icc 0 b) (h '' Icc 0 b) D Dm := ⟨hdif, hdif, hbox, rfl⟩
  have hr : ∀ p ∈ D, rm (h p.1, h p.2) = r p := by
    intro p hp; dsimp [rm]
    rw [hdif.leftInvOn (hbox hp).1, hdif.leftInvOn (hbox hp).2]
  have hφ : ∀ p ∈ D, φm (h p.1, h p.2) = φ p := by
    intro p hp; dsimp [φm]
    rw [hdif.leftInvOn (hbox hp).1, hdif.leftInvOn (hbox hp).2]
  have hΩ : ∀ p ∈ D, Ωm (h p.1, h p.2) =
      Ω p / (derivWithin h (Icc 0 b) p.1 * derivWithin h (Icc 0 b) p.2) := by
    intro p hp; dsimp only [Ωm]
    rw [hdif.leftInvOn (hbox hp).1, hdif.leftInvOn (hbox hp).2]
  refine ⟨hdif, h0, ?_, (isDoubleNullSolution_reparam_iff R hr hφ hΩ).mpr hsol,
    diagonal_regularCentre R hr hφ hΩ hsol hRC, ?_⟩
  · simpa only [h0] using diagonalImage_triangle hb hdif
  · rintro v ⟨s, hs, rfl⟩
    have hi0 : hi 0 = 0 := by
      simpa only [h0] using hdif.leftInvOn (show (0 : ℝ) ∈ Icc 0 b from ⟨le_rfl, hb.le⟩)
    change r (hi 0, hi (h s)) = h s / 2 ∧ φ (hi 0, hi (h s)) = φd (h s / 2)
    rw [hi0, hdif.leftInvOn hs]
    have he : h s / 2 = r (0, s) := by dsimp [h]; ring
    rw [he]
    exact ⟨rfl, hφcone s hs⟩

end CriticalCollapse.GAb1
