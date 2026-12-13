module

public import CriticalCollapse.Proofs.BpMon4.RadiusWave

@[expose] public section

namespace CriticalCollapse.BpMon4

/-- Graph node GT-08(e): the Hawking mass is
nonnegative throughout a development, by integrating its outgoing flux from
the zero-mass centre. -/
theorem gt08_massNonnegative
    {k : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hdev : IsDevelopment k Λ rIn φd D Ω2 r φ)
    (hΛ : Λ < 0) {u v : ℝ} (hp : (u, v) ∈ D) :
    0 ≤ hawkingMass Λ D Ω2 r (u, v) := by
  have hdom := hdev.2.1 hp
  have hsol := hdev.2.2.2.2.2.1
  have huni := hsol.2.1
  have hrad3 : ContDiffOn ℝ 3 r D := by
    have hr := hsol.2.2.2.1
    exact hr.of_le (by have hk := hsol.1; norm_cast at hk ⊢; omega)
  have hrad2 : ContDiffOn ℝ 2 r D := hrad3.of_le (by norm_num)
  have hmass1 : ContDiffOn ℝ 1 (fun q => hawkingMass Λ D Ω2 r q) D := by
    have hΩ1 : ContDiffOn ℝ 1 Ω2 D := by
      have hΩ := hsol.2.2.1
      exact hΩ.of_le (by have hk := hsol.1; norm_cast at hk ⊢; omega)
    have hΩinv : ContDiffOn ℝ 1 (fun q => (Ω2 q)⁻¹) D := by
      apply ContDiffOn.inv hΩ1
      intro q hq
      exact ne_of_gt (hsol.2.2.2.2.2.1 q hq)
    have hdu : ContDiffOn ℝ 1 (partialU D r) D :=
      DoubleNull.contDiffOn_partialU (n := 1) hrad2 huni
    have hdv : ContDiffOn ℝ 1 (partialV D r) D :=
      DoubleNull.contDiffOn_partialV (n := 1) hrad2 huni
    have hr1 : ContDiffOn ℝ 1 r D := hrad2.of_le (by norm_num)
    unfold hawkingMass
    fun_prop
  have hseg : ∀ s ∈ Set.uIcc u v, (u, s) ∈ D := by
    intro s hs
    have huv : u ≤ s ∧ s ≤ v := by
      rw [Set.uIcc_of_le hdom.2.1] at hs
      exact hs
    have hqdom : (u, s) ∈ domainOfDependence rIn :=
      ⟨hdom.1, huv.1, le_trans huv.2 hdom.2.2⟩
    exact hdev.2.2.2.1 (u, v) hp (u, s) hqdom le_rfl huv.2
  have hftc := Energy2.integral_partialV_segment huni hmass1 hseg
  have hdiagDom : (u, u) ∈ domainOfDependence rIn := by
    change 0 ≤ u ∧ u ≤ u ∧ u ≤ 2 * rIn
    exact ⟨hdom.1, le_rfl, le_trans hdom.2.1 hdom.2.2⟩
  have hdiag : (u, u) ∈ D :=
    hdev.2.2.2.1 (u, v) hp (u, u) hdiagDom le_rfl hdom.2.1
  have hzero : hawkingMass Λ D Ω2 r (u, u) = 0 :=
    hdev.2.2.2.2.2.2.2.1 (u, u) hdiag rfl
  have hderiv : ∀ s ∈ Set.uIcc u v,
      0 ≤ partialV D (fun q => hawkingMass Λ D Ω2 r q) (u, s) := by
    intro s hs
    have hq := hseg s hs
    exact (gt08_massDerivativeSigns hdev hΛ hq).1
  have hnonneg : 0 ≤ ∫ s in u..v,
      partialV D (fun q => hawkingMass Λ D Ω2 r q) (u, s) := by
    apply intervalIntegral.integral_nonneg hdom.2.1
    intro s hs
    apply hderiv s
    rw [Set.uIcc_of_le hdom.2.1]
    exact hs
  rw [hftc, hzero] at hnonneg
  linarith

/-- Graph node GT-08: all clauses (a)-(e),
including the centre lower bound on K and Hawking-mass nonnegativity, for each
development with its standing Λ < 0 hypothesis. -/
theorem gt08_complete
    {k : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hdev : IsDevelopment k Λ rIn φd D Ω2 r φ)
    (hΛ : Λ < 0) :
    (∀ p ∈ D, partialU D (partialV D r) p = Λ * Ω2 p * r p / 2 ∧
      partialU D (partialV D r) p ≤ 0 ∧
      (p ∉ centerLine → partialU D (partialV D r) p < 0)) ∧
    (∀ p ∈ D, partialU D r p < 0) ∧
    (∀ p ∈ D, partialV D r p ≤ 1 / 2 ∧
      0 ≤ r p ∧ r p ≤ (p.2 - p.1) / 2) ∧
    (∀ p ∈ D, (p.2, p.2) ∈ D →
      partialV D r p ≥ partialV D r (p.2, p.2) ∧
      0 < partialV D r (p.2, p.2)) ∧
    (∀ p ∈ D,
      partialV D (fun q => hawkingMass Λ D Ω2 r q) p ≥ 0 ∧
      0 ≤ hawkingMass Λ D Ω2 r p ∧
      (0 ≤ partialV D r p →
        partialU D (fun q => hawkingMass Λ D Ω2 r q) p ≤ 0) ∧
      (partialV D r p ≤ 0 →
        0 ≤ partialU D (fun q => hawkingMass Λ D Ω2 r q) p)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    exact gt08_radiusMixedEquation hdev hΛ hp
  · intro p hp
    exact gt08_duRadiusNegative hdev hΛ hp
  · intro p hp
    exact ⟨gt08_dvRadiusHalf hdev hΛ hp,
      (gt08_radiusFlatBound hdev hΛ hp).1,
      (gt08_radiusFlatBound hdev hΛ hp).2⟩
  · intro p hp hdiag
    exact gt08_diagonalLowerBound hdev hΛ hp hdiag
  · intro p hp
    have hm := gt08_massDerivativeSigns hdev hΛ hp
    exact ⟨hm.1, gt08_massNonnegative hdev hΛ hp, hm.2.1, hm.2.2⟩

end CriticalCollapse.BpMon4
