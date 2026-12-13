module

public import CriticalCollapse.Proofs.Gt05b.TriangleWave
public import CriticalCollapse.Proofs.Gt05b.GaugeInterval
public import CriticalCollapse.Proofs.Gt05b.ForwardGauge

@[expose] public section

namespace CriticalCollapse.Gt05b

open Set CentreExt DoubleNull

/-- Graph node GT-34: every model-chart solution
with regular centre on a closed centre triangle admits the reverse centre-normalised
gauge. The source centre trace is `a(t)=∂v r(t,t)`, its primitive is `C^{k+1}`,
the frozen solution is transported, and the transformed centre has `∂v̄r̄=1/2`
and `Ω̄²=1`. All one-sided centre geometry is proved from the triangle. -/
theorem gt34_modelToCentreNormalised_centreTriangle {k : ℕ} {Λ a b : ℝ}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hab : a < b)
    (hsol : IsDoubleNullSolution k Λ (centreTriangle a b) Ω2 r φ)
    (hRC : HasRegularCentreOn Λ (centreTriangle a b) centerLine Ω2 r) :
    let D := centreTriangle a b
    let g := centreGauge D r a
    let gi := Function.invFunOn g (Icc a b)
    let Db := (fun p : ℝ × ℝ => (g p.1, g p.2)) '' D
    let rb := fun p : ℝ × ℝ => r (gi p.1, gi p.2)
    let φb := fun p : ℝ × ℝ => φ (gi p.1, gi p.2)
    let Ω2b := fun p : ℝ × ℝ => Ω2 (gi p.1, gi p.2) /
      (derivWithin g (Icc a b) (gi p.1) * derivWithin g (Icc a b) (gi p.2))
    IsIncrDiffeoOn (k + 1) g gi (Icc a b) (g '' Icc a b) ∧
    (∀ t ∈ Icc a b, derivWithin g (Icc a b) t = 2 * partialV D r (t, t)) ∧
    IsDoubleNullSolution k Λ Db Ω2b rb φb ∧
    ∀ t ∈ Icc a b, (g t, g t) ∈ Db ∧
      partialV Db rb (g t, g t) = 1 / 2 ∧ Ω2b (g t, g t) = 1 := by
  have hseg : BPIds2.HasCentreSegments (centreTriangle a b) := by
    simpa using BPIds2.gt04_segments_inter_centreTriangle hab isOpen_univ
  have h := gt34_regularCentre_of_solution hsol (fun _ hp => hp.2.1) hseg hRC
  apply gt34_back_toCentreNormalised hsol h hab
  · intro t ht
    exact ⟨ht.1, le_rfl, ht.2⟩
  · intro p hp
    exact ⟨⟨hp.1, hp.2.1.trans hp.2.2⟩, ⟨hp.1.trans hp.2.1, hp.2.2⟩⟩

/-- Graph node GT-05#r-factorisation-wave-form:
the full conclusion carrier implies the explicitly requested zero derivative of `R`. -/
theorem gt05_centreFactorDerivative_zero {k : ℕ} {D : Set (ℝ × ℝ)}
    {r φ : ℝ × ℝ → ℝ} (h : FactorisationWaveForm k D r φ) {t : ℝ} (ht : (t, t) ∈ D) :
    partialU (rhoTDomain D) (radiusFactor D r) (0, t) = 0 := by
  rw [h.centreDerivative t ht, h.centreSecondZero t ht, mul_zero]

/-- Graph node GT-34: starting in the model
gauge, the forward cone-radius gauge after reverse centre normalization is
exactly the inverse of the constructed `g`. Thus the model cone is recovered,
including its origin, rather than merely rescaled by an arbitrary constant. -/
theorem gt34_modelGauge_roundTrip_centreTriangle {k : ℕ} {Λ b : ℝ}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hb : 0 < b)
    (hsol : IsDoubleNullSolution k Λ (centreTriangle 0 b) Ω2 r φ)
    (hRC : HasRegularCentreOn Λ (centreTriangle 0 b) centerLine Ω2 r)
    (hcone : ∀ v ∈ Icc 0 b, r (0, v) = v / 2) :
    let g := centreGauge (centreTriangle 0 b) r 0
    let gi := Function.invFunOn g (Icc 0 b)
    let rb := fun p : ℝ × ℝ => r (gi p.1, gi p.2)
    let h := fun s => 2 * rb (0, s)
    (∀ t ∈ Icc 0 b, h (g t) = t) ∧
      ∀ s ∈ g '' Icc 0 b, g (h s) = s := by
  dsimp only
  let g := centreGauge (centreTriangle 0 b) r 0
  let gi := Function.invFunOn g (Icc 0 b)
  have hdif : IsIncrDiffeoOn (k + 1) g gi (Icc 0 b) (g '' Icc 0 b) :=
    (gt34_modelToCentreNormalised_centreTriangle hb hsol hRC).1
  have h0 : g 0 = 0 := by simp [g, centreGauge]
  have hmem0 : (0 : ℝ) ∈ Icc 0 b := ⟨le_rfl, hb.le⟩
  have hgi0 : gi 0 = 0 := by
    have hi := hdif.leftInvOn hmem0
    change gi (g 0) = 0 at hi
    rwa [h0] at hi
  have he : ∀ t ∈ Icc 0 b, 2 * r (gi 0, gi (g t)) = t := by
    intro t ht
    rw [hgi0, hdif.leftInvOn ht, hcone t ht]
    ring
  refine ⟨he, ?_⟩
  rintro s ⟨t, ht, rfl⟩
  rw [he t ht]

end CriticalCollapse.Gt05b
