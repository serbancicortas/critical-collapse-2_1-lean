module

public import CriticalCollapse.Proofs.Gt14p2.Transport

@[expose] public section

namespace CriticalCollapse.LocexLean

open Set DoubleNull CentreExt

/-- Graph node P:local-existence-at-center-proposition#constraints-propagation-reduction
(arXiv v1 L.890): vanishing unrenormalized constraints give the two frozen Ray equations. -/
theorem locexConstraints_ray_of_zero {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 2 r D) (hΩ : ContDiffOn ℝ 1 Ω2 D)
    {p : ℝ × ℝ} (hp : p ∈ D) (hpos : 0 < Ω2 p)
    (hc : GT03.constraintU D Ω2 r φ p = 0 ∧ GT03.constraintV D Ω2 r φ p = 0) :
    partialU D (fun q => (Ω2 q)⁻¹ * partialU D r q) p =
        -((Ω2 p)⁻¹ * r p * partialU D φ p ^ 2) ∧
    partialV D (fun q => (Ω2 q)⁻¹ * partialV D r q) p =
        -((Ω2 p)⁻¹ * r p * partialV D φ p ^ 2) := by
  have hdΩ := hΩ.differentiableOn (by norm_num) p hp
  have hne := hpos.ne'
  have hdi : DifferentiableWithinAt ℝ (fun q => (Ω2 q)⁻¹) D p := hdΩ.inv hne
  have hi :
      partialU D (fun q => (Ω2 q)⁻¹) p = -(Ω2 p)⁻¹ ^ 2 * partialU D Ω2 p ∧
      partialV D (fun q => (Ω2 q)⁻¹) p = -(Ω2 p)⁻¹ ^ 2 * partialV D Ω2 p := by
    have he := ((hasFDerivAt_inv' hne).comp_hasFDerivWithinAt p
      hdΩ.hasFDerivWithinAt).fderivWithin (hD p hp)
    constructor
    · have hu := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (1, 0)) he
      simpa [partialU, Function.comp_def, pow_two, mul_comm, mul_left_comm, mul_assoc] using hu
    · have hv := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0, 1)) he
      simpa [partialV, Function.comp_def, pow_two, mul_comm, mul_left_comm, mul_assoc] using hv
  have hdu := differentiableWithinAt_partialU hr hD hp
  have hdv := differentiableWithinAt_partialV hr hD hp
  rw [partialU_mul (hD p hp) hdi hdu, partialV_mul (hD p hp) hdi hdv, hi.1, hi.2]
  unfold GT03.constraintU GT03.constraintV at hc
  rw [GT03.partialU_log (hD p hp) hdΩ hne, GT03.partialV_log (hD p hp) hdΩ hne] at hc
  constructor
  · linear_combination (Ω2 p)⁻¹ * hc.1
  · linear_combination (Ω2 p)⁻¹ * hc.2

/-- Graph node P:local-existence-at-center-proposition#constraints-propagation-reduction
(arXiv v1 L.890; GT-14p#constraints-and-rc, GENERAL-THEORY L.509–514): solving only the three
wave equations with the centre data gives every second radius jet zero on the centre,
both propagated constraints, and the full frozen C² double-null solution. -/
theorem localExistenceAtCenter_constraintsPropagationReduction
    {a b Λ : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (hab : a < b) (h : GT03.IsDoubleNullWaveSystem Λ (centreTriangle a b) Ω2 r φ)
    (hd : GT14p2.CentreData a b Ω2 r φ F) :
    (∀ t ∈ Icc a b,
      partialU (centreTriangle a b) (partialU (centreTriangle a b) r) (t,t) = 0 ∧
      partialU (centreTriangle a b) (partialV (centreTriangle a b) r) (t,t) = 0 ∧
      partialV (centreTriangle a b) (partialU (centreTriangle a b) r) (t,t) = 0 ∧
      partialV (centreTriangle a b) (partialV (centreTriangle a b) r) (t,t) = 0) ∧
    (∀ p ∈ centreTriangle a b,
      GT03.constraintU (centreTriangle a b) Ω2 r φ p = 0 ∧
      GT03.constraintV (centreTriangle a b) Ω2 r φ p = 0) ∧
    IsDoubleNullSolution 2 Λ (centreTriangle a b) Ω2 r φ := by
  have hc := (GT14p2.gt14p_constraintsAndMass hab h hd).1
  refine ⟨fun t ht => GT14p2.gt14p_centre_second_jets hab h hd ht, hc,
    by norm_num, h.uniqueDiffOn, h.contDiffOn_Ω2, h.contDiffOn_r,
    h.contDiffOn_φ, h.Ω2_pos, ?_⟩
  intro p hp
  obtain ⟨hφ, hr, hΩ⟩ := h.wave p hp
  obtain ⟨hu, hv⟩ := locexConstraints_ray_of_zero h.uniqueDiffOn
    (h.contDiffOn_r.of_le (by norm_num)) (h.contDiffOn_Ω2.of_le (by norm_num)) hp
    (h.Ω2_pos p hp) (hc p hp)
  exact ⟨hφ, hr, hΩ, hu, hv⟩


/-- Graph node P:local-existence-at-center-proposition#constraints-propagation-reduction
(arXiv v1 L.868–877, L.831): the paper's centre-normalized gauge and centre datum
imply the radial form of the centre data consumed by GT-14p. -/
theorem locexConstraints_centreData {a b Λ : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (hab : a < b) (h : GT03.IsDoubleNullWaveSystem Λ (centreTriangle a b) Ω2 r φ)
    (hn : Model2.IsCenterNormalized (centreTriangle a b) r)
    (hd : Model2.HasCenterData (centreTriangle a b) Ω2 φ F) :
    GT14p2.CentreData a b Ω2 r φ F := by
  intro t ht
  have hp : (t,t) ∈ centreTriangle a b := ⟨ht.1, le_rfl, ht.2⟩
  have hz : ∀ s ∈ Icc a b, r (s,s) = 0 := by
    intro s hs
    have hps : (s,s) ∈ centreTriangle a b := ⟨hs.1, le_rfl, hs.2⟩
    have hmem : (s,s) ∈ centreTriangle a b ∩ centerLine := ⟨hps, rfl⟩
    rw [← hn.1] at hmem
    exact hmem.2
  have hsum := GT14p2.gt14p_trace_sum hab ht
    (h.contDiffOn_r.differentiableOn (by norm_num)) hz
  have hv := hn.2 t hp
  obtain ⟨-, hf, hfu, hfv, hΩ, hΩu, hΩv⟩ := hd t hp
  have dΩ := h.contDiffOn_Ω2.differentiableOn (by norm_num) _ hp
  have hne := (h.Ω2_pos _ hp).ne'
  refine ⟨hz t ht, by linarith, by rw [hΩ, Real.log_one], ?_, hf, by rw [hfu,hfv]; ring⟩
  rw [GT03.partialU_log (h.uniqueDiffOn _ hp) dΩ hne,
    GT03.partialV_log (h.uniqueDiffOn _ hp) dΩ hne, hΩu, hΩv]
  ring

/-- Graph node P:local-existence-at-center-proposition#constraints-propagation-reduction
(arXiv v1 L.890): source-facing export in the landed centre gauge and data predicates.
Only the three wave equations are assumed; both Ray equations are conclusions. -/
theorem localExistenceAtCenter_constraintsPropagationReduction_fromGauge
    {a b Λ : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (hab : a < b) (h : GT03.IsDoubleNullWaveSystem Λ (centreTriangle a b) Ω2 r φ)
    (hn : Model2.IsCenterNormalized (centreTriangle a b) r)
    (hd : Model2.HasCenterData (centreTriangle a b) Ω2 φ F) :
    (∀ t ∈ Icc a b,
      partialU (centreTriangle a b) (partialU (centreTriangle a b) r) (t,t) = 0 ∧
      partialU (centreTriangle a b) (partialV (centreTriangle a b) r) (t,t) = 0 ∧
      partialV (centreTriangle a b) (partialU (centreTriangle a b) r) (t,t) = 0 ∧
      partialV (centreTriangle a b) (partialV (centreTriangle a b) r) (t,t) = 0) ∧
    (∀ p ∈ centreTriangle a b,
      GT03.constraintU (centreTriangle a b) Ω2 r φ p = 0 ∧
      GT03.constraintV (centreTriangle a b) Ω2 r φ p = 0) ∧
    IsDoubleNullSolution 2 Λ (centreTriangle a b) Ω2 r φ :=
  localExistenceAtCenter_constraintsPropagationReduction hab h
    (locexConstraints_centreData hab h hn hd)

end CriticalCollapse.LocexLean
