module

public import CriticalCollapse.Proofs.C3Gauge.Common
public import CriticalCollapse.Proofs.Core239.ModelSolution

@[expose] public section

namespace CriticalCollapse.Core239

open Set CentreExt DoubleNull Gt05b GAb1 C3Gauge SmallSet2.Unique

/-- Graph node CTX-VC, C² uniqueness bridge (653;
GT-34): a classical C² regular-centre
solution on a closed triangle admits the increasing C³ cone-radius
model gauge, preserving the frozen C² solution and regular centre.
This is the k=2 specialization of the same transport argument used by C3-G. -/
theorem ctxVc_modelGauge {Λ b : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hb : 0 < b)
    (hs : IsDoubleNullSolution 2 Λ (centreTriangle 0 b) Ω r φ)
    (hc : HasRegularCentreOn Λ (centreTriangle 0 b) centerLine Ω r) :
    let h := fun s => 2 * r (0, s)
    let hi := Function.invFunOn h (Icc 0 b)
    let D := centreTriangle 0 b
    let Dm := (fun p : ℝ × ℝ => (h p.1, h p.2)) '' D
    let rm := fun p : ℝ × ℝ => r (hi p.1, hi p.2)
    let φm := fun p : ℝ × ℝ => φ (hi p.1, hi p.2)
    let Ωm := fun p : ℝ × ℝ => Ω (hi p.1, hi p.2) /
      (derivWithin h (Icc 0 b) (hi p.1) * derivWithin h (Icc 0 b) (hi p.2))
    ContDiffOn ℝ 3 h (Icc 0 b) ∧
    (∀ s ∈ Icc 0 b, 0 < derivWithin h (Icc 0 b) s) ∧
    IsIncrDiffeoOn 3 h hi (Icc 0 b) (h '' Icc 0 b) ∧ h 0 = 0 ∧
    Dm = centreTriangle 0 (h b) ∧
    IsDoubleNullSolution 2 Λ Dm Ωm rm φm ∧
    HasRegularCentreOn Λ Dm centerLine Ωm rm ∧
    ∀ v ∈ h '' Icc 0 b, rm (0, v) = v / 2 := by
  dsimp only
  let h : ℝ → ℝ := fun s => 2 * r (0, s)
  let hi := Function.invFunOn h (Icc 0 b)
  let D := centreTriangle 0 b
  let Dm := (fun p : ℝ × ℝ => (h p.1, h p.2)) '' D
  let rm := fun p : ℝ × ℝ => r (hi p.1, hi p.2)
  let φm := fun p : ℝ × ℝ => φ (hi p.1, hi p.2)
  let Ωm := fun p : ℝ × ℝ => Ω (hi p.1, hi p.2) /
    (derivWithin h (Icc 0 b) (hi p.1) * derivWithin h (Icc 0 b) (hi p.2))
  have hg := Model2.gt33_coneGaugeMap (k := 2) hb
    (fun s hs => (show (0, s) ∈ D from ⟨le_rfl, hs.1, hs.2⟩))
    hs.2.2.2.1 (fun s ht => c3G_outgoingPositive hΛ.le hb hs hc _ ⟨le_rfl, ht.1, ht.2⟩)
  have hdif : IsIncrDiffeoOn 3 h hi (Icc 0 b) (h '' Icc 0 b) := hg.1
  have h0 : h 0 = 0 := by
    have hr0 := hc.1 (0, 0) ⟨⟨le_rfl, le_rfl, hb.le⟩, rfl⟩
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
    intro p hp; dsimp [Ωm]
    rw [hdif.leftInvOn (hbox hp).1, hdif.leftInvOn (hbox hp).2]
  refine ⟨hdif.contDiffOn, fun s ht => hdif.derivWithin_pos (by norm_num) ht,
    hdif, h0, ?_, (isDoubleNullSolution_reparam_iff R hr hφ hΩ).mpr hs,
    diagonal_regularCentre R hr hφ hΩ hs hc, ?_⟩
  · simpa only [h0] using diagonalImage_triangle hb hdif
  · rintro v ⟨s, ht, rfl⟩
    have hi0 : hi 0 = 0 := by
      simpa only [h0] using hdif.leftInvOn (show (0 : ℝ) ∈ Icc 0 b from ⟨le_rfl, hb.le⟩)
    change r (hi 0, hi (h s)) = h s / 2
    rw [hi0, hdif.leftInvOn ht]
    dsimp [h]; ring

/-- Graph node CTX-VC, regular-centre carrier (652): every source centre-normalized classical solution has the full
frozen regular-centre condition on its closed null triangle. -/
theorem classUJ_regularCentre {Λ t₀ δ : ℝ} {F : ℝ → ℝ}
    (hΛ : Λ < 0) (hδ : 0 < δ) {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hX : X ∈ Loc4.classUJ Λ F t₀ δ) :
    HasRegularCentreOn Λ (centreTriangle t₀ (t₀ + δ)) centerLine
      (fun q => Real.exp (toNullField X.2.1 q)) (toNullField X.1) := by
  have hRC := GtCt14.gtCt14_constraints hΛ hδ hX
  have hcen := hX.2.2.2.2.2.2.2
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    have he : p.1 = p.2 := hp.2
    have hq : (0, p.2) ∈ Loc4.deltaJ t₀ δ :=
      ⟨le_rfl, by linarith, by linarith [hp.1.1], by linarith [hp.1.2.2]⟩
    have hh := (hcen (0, p.2) ⟨hq, rfl⟩).1
    change X.1 (rhoTMap p) = 0
    have hm : rhoTMap p = (0, p.2) := by
      dsimp [rhoTMap]
      ext <;> dsimp <;> linarith
    rwa [hm]
  · intro p hp
    exact hRC.2.2 p hp.1 (lt_of_le_of_ne hp.1.2.1 (fun he => hp.2 he))
  · intro p hp
    have he : p.1 = p.2 := hp.2
    have ht : p.2 ∈ Icc t₀ (t₀ + δ) := ⟨by linarith [hp.1.1], hp.1.2.2⟩
    have hh := hRC.2.1 p.2 ht
    have hm : p = (p.2, p.2) := Prod.ext he rfl
    rwa [hm]

end CriticalCollapse.Core239
