module

public import CriticalCollapse.Proofs.CentreGauge2.Propagation
public import CriticalCollapse.Proofs.Model2.Displays

@[expose] public section

namespace CriticalCollapse.CentreGauge2

open Set

/-- Graph node P:data-at-center-definition#centre-gauge-consequences,
(main-2026-12-04.tex L.812): the zero diagonal trace, including one-sided
endpoints, and the normalized outgoing derivative give the incoming derivative. -/
theorem centreGauge_radiusPartialU {D : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : DifferentiableOn ℝ r D)
    (hnorm : Model2.IsCenterNormalized D r) (hseg : BPIds2.HasCentreSegments D)
    {t : ℝ} (hp : (t, t) ∈ D) : partialU D r (t, t) = -1 / 2 := by
  have hz : ∀ s : ℝ, (s, s) ∈ D → r (s, s) = 0 := by
    intro s hs
    exact ((Set.ext_iff.mp hnorm.1 (s, s)).mpr ⟨hs, rfl⟩).2
  have ht := Ode3.partialU_add_partialV_eq_zero_of_const_on_diagonal (hr _ hp)
    hz (BPIds2.gt04_uniqueDiff_centreTrace hseg hp) (hD _ hp) hp
  have hv := hnorm.2 t hp
  linarith

/-- Graph node P:data-at-center-definition#centre-gauge-consequences,
(main-2026-12-04.tex L.812,L.819-822): the two centre radius partials and
unit lapse give zero Hawking mass, for every real cosmological constant. -/
theorem centreGauge_radiusAndMass {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r : ℝ × ℝ → ℝ} (hD : UniqueDiffOn ℝ D)
    (hr : DifferentiableOn ℝ r D) (hnorm : Model2.IsCenterNormalized D r)
    (hseg : BPIds2.HasCentreSegments D)
    (hΩ : ∀ s : ℝ, (s, s) ∈ D → Ω2 (s, s) = 1)
    {t : ℝ} (hp : (t, t) ∈ D) :
    partialU D r (t, t) = -1 / 2 ∧ hawkingMass Λ D Ω2 r (t, t) = 0 := by
  have hu := centreGauge_radiusPartialU hD hr hnorm hseg hp
  refine ⟨hu, ?_⟩
  have hz := ((Set.ext_iff.mp hnorm.1 (t, t)).mpr ⟨hp, rfl⟩).2
  simp [hawkingMass, hΩ t hp, hz, hu, hnorm.2 t hp]
  ring

/-- Graph node P:data-at-center-definition#centre-gauge-consequences,
(main-2026-12-04.tex L.812,L.819-822): all centre consequences under the minimal
standing radius-wave and Ray setting. The incoming mass derivative needs no
closure-interior premise; the outgoing one has precisely its amended scope.
The zero lapse derivatives and scalar C¹ regularity are not needed in this proof. -/
theorem pDataAtCenterDefinition_centreGaugeConsequences
    {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 2 r D)
    (hΩ : ContDiffOn ℝ 1 Ω2 D) (hpos : ∀ p ∈ D, 0 < Ω2 p)
    (hnorm : Model2.IsCenterNormalized D r) (hseg : BPIds2.HasCentreSegments D)
    (hΩcentre : ∀ t : ℝ, (t, t) ∈ D → Ω2 (t, t) = 1)
    (hwr : ∀ p ∈ D, 2 * partialU D (partialV D r) p = Λ * Ω2 p * r p)
    (hru : ∀ p ∈ D, partialU D (fun q => (Ω2 q)⁻¹ * partialU D r q) p =
      -((Ω2 p)⁻¹ * r p * partialU D φ p ^ 2))
    (hrv : ∀ p ∈ D, partialV D (fun q => (Ω2 q)⁻¹ * partialV D r q) p =
      -((Ω2 p)⁻¹ * r p * partialV D φ p ^ 2))
    {t : ℝ} (hp : (t, t) ∈ D) :
    partialU D r (t, t) = -1 / 2 ∧ hawkingMass Λ D Ω2 r (t, t) = 0 ∧
    partialU D (fun q => hawkingMass Λ D Ω2 r q) (t, t) = 0 ∧
    ((t, t) ∈ closure (interior D) →
      partialV D (fun q => hawkingMass Λ D Ω2 r q) (t, t) = 0) := by
  have hb := centreGauge_radiusAndMass (Λ := Λ) hD (hr.differentiableOn (by norm_num))
    hnorm hseg hΩcentre hp
  have hz := ((Set.ext_iff.mp hnorm.1 (t, t)).mpr ⟨hp, rfl⟩).2
  refine ⟨hb.1, hb.2, ?_, ?_⟩
  · rw [centreGauge_mass_du_from_radiusRay hD hr hΩ hpos hp (hwr _ hp) (hru _ hp), hz]
    ring
  · intro hpi
    rw [centreGauge_mass_dv_from_radiusRay hD hr hΩ hpos hp hpi (hwr _ hp) (hrv _ hp), hz]
    ring

/-- Graph node P:data-at-center-definition#centre-gauge-consequences,
(main-2026-12-04.tex L.812,L.819-822): a frozen double-null solution and the
centre data give all four identities at every centre point in closure(interior D). -/
theorem centreGauge_of_solution {k : ℕ} {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} {φΓ : ℝ → ℝ}
    (hsol : IsDoubleNullSolution k Λ D Ω2 r φ)
    (hnorm : Model2.IsCenterNormalized D r) (hseg : BPIds2.HasCentreSegments D)
    (hdata : Model2.HasCenterData D Ω2 φ φΓ)
    {t : ℝ} (hp : (t, t) ∈ D) (hpi : (t, t) ∈ closure (interior D)) :
    partialU D r (t, t) = -1 / 2 ∧ hawkingMass Λ D Ω2 r (t, t) = 0 ∧
    partialU D (fun q => hawkingMass Λ D Ω2 r q) (t, t) = 0 ∧
    partialV D (fun q => hawkingMass Λ D Ω2 r q) (t, t) = 0 := by
  have hr2 : ContDiffOn ℝ 2 r D :=
    hsol.2.2.2.1.of_le (by have hk := hsol.1; norm_cast at hk ⊢; omega)
  have hΩ1 : ContDiffOn ℝ 1 Ω2 D :=
    hsol.2.2.1.of_le (by have hk := hsol.1; norm_cast at hk ⊢; omega)
  have h := pDataAtCenterDefinition_centreGaugeConsequences hsol.2.1 hr2 hΩ1
    hsol.2.2.2.2.2.1 hnorm hseg (fun s hs => (hdata s hs).2.2.2.2.1)
    (fun p hp => (hsol.2.2.2.2.2.2 p hp).2.1)
    (fun p hp => (hsol.2.2.2.2.2.2 p hp).2.2.2.1)
    (fun p hp => (hsol.2.2.2.2.2.2 p hp).2.2.2.2) hp
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2 hpi⟩

end CriticalCollapse.CentreGauge2
