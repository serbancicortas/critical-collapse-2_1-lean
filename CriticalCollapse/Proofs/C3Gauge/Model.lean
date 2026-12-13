module

public import CriticalCollapse.Proofs.C3Gauge.Common

@[expose] public section

namespace CriticalCollapse.C3Gauge

open Set CentreExt DoubleNull Gt05b GAb1

/-- Graph node C3-G (common setting L.49):
the cone-radius map h=2r(0,·) is C⁴ with positive within derivative, is a C⁴
interval diffeomorphism, and transports the C³ regular-centre solution to a
C³ model-gauge solution. Centre normalization is unnecessary for this direction. -/
theorem c3G_modelGauge {Λ b : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hb : 0 < b)
    (hs : IsDoubleNullSolution 3 Λ (centreTriangle 0 b) Ω r φ)
    (hc : HasRegularCentreOn Λ (centreTriangle 0 b) centerLine Ω r) :
    let h := fun s => 2 * r (0, s)
    let hi := Function.invFunOn h (Icc 0 b)
    let D := centreTriangle 0 b
    let Dm := (fun p : ℝ × ℝ => (h p.1, h p.2)) '' D
    let rm := fun p : ℝ × ℝ => r (hi p.1, hi p.2)
    let φm := fun p : ℝ × ℝ => φ (hi p.1, hi p.2)
    let Ωm := fun p : ℝ × ℝ => Ω (hi p.1, hi p.2) /
      (derivWithin h (Icc 0 b) (hi p.1) * derivWithin h (Icc 0 b) (hi p.2))
    ContDiffOn ℝ 4 h (Icc 0 b) ∧
    (∀ s ∈ Icc 0 b, 0 < derivWithin h (Icc 0 b) s) ∧
    IsIncrDiffeoOn 4 h hi (Icc 0 b) (h '' Icc 0 b) ∧ h 0 = 0 ∧
    Dm = centreTriangle 0 (h b) ∧
    IsDoubleNullSolution 3 Λ Dm Ωm rm φm ∧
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
  have hg := Model2.gt33_coneGaugeMap (k := 3) hb
    (fun s hs => (show (0, s) ∈ D from ⟨le_rfl, hs.1, hs.2⟩))
    hs.2.2.2.1 (fun s ht => c3G_outgoingPositive hΛ.le hb hs hc _ ⟨le_rfl, ht.1, ht.2⟩)
  have hdif : IsIncrDiffeoOn 4 h hi (Icc 0 b) (h '' Icc 0 b) := hg.1
  have h0 : h 0 = 0 := by
    have hr0 := hc.1 (0, 0) ⟨⟨le_rfl, le_rfl, hb.le⟩, rfl⟩
    dsimp [h]; rw [hr0]; ring
  have hbox : D ⊆ Icc 0 b ×ˢ Icc 0 b := fun p hp =>
    ⟨⟨hp.1, hp.2.1.trans hp.2.2⟩, ⟨hp.1.trans hp.2.1, hp.2.2⟩⟩
  have R : IsNullReparam 4 h hi h hi (Icc 0 b) (h '' Icc 0 b)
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

end CriticalCollapse.C3Gauge
