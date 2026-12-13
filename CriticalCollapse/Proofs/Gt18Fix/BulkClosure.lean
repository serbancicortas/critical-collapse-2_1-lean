module

public import CriticalCollapse.Proofs.Gt18Fix.FluxBounds

@[expose] public section

namespace CriticalCollapse.Gt18Fix.Analysis

open Set MeasureTheory DoubleNull Gt18p

/-- Graph node GT-18p#source-L2-gronwall-closure: the actual flux supremum is finite, nonnegative and bounds each flux. -/
theorem gt18p_fluxMax_bounds {Λ d a s : ℝ} (hd : 0 < d)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (H : CentreComparison Λ d Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) (ha : a ∈ Icc 0 d) (hs : s ∈ Icc 0 a) :
    0 ≤ fluxMax (CentreExt.centreTriangle 0 d) r₁ (delta φ₁ φ₂) s a ∧
    ∀ p ∈ pastTriangle s a, weightedFlux (CentreExt.centreTriangle 0 d) r₁ (delta φ₁ φ₂) p.1 p.2 ≤
      fluxMax (CentreExt.centreTriangle 0 d) r₁ (delta φ₁ φ₂) s a := by
  obtain ⟨C, -, hCb⟩ := gt18p_flux_le_bulk_source hd H
  have hb : BddAbove ((fun p => weightedFlux (CentreExt.centreTriangle 0 d) r₁ (delta φ₁ φ₂) p.1 p.2) '' pastTriangle s a) :=
    ⟨_, by rintro r ⟨p, hp, rfl⟩; exact hCb a ha s hs p hp⟩
  have hpoint : ∀ p ∈ pastTriangle s a, weightedFlux (CentreExt.centreTriangle 0 d) r₁ (delta φ₁ φ₂) p.1 p.2 ≤
      fluxMax (CentreExt.centreTriangle 0 d) r₁ (delta φ₁ φ₂) s a := fun p hp => le_csSup hb ⟨p, hp, rfl⟩
  refine ⟨?_, hpoint⟩
  simpa only [weightedFlux, intervalIntegral.integral_same, add_zero] using
    hpoint (0, 0) ⟨le_rfl, hs.1, le_rfl, ha.1⟩

/-- Graph node GT-18p#source-L2-gronwall-closure:
the flux supremum has the source's actual bulk/source bound, uniformly in the
restricted endpoint and incoming cutoff. -/
theorem gt18p_fluxMax_le_bulk_source {Λ d : ℝ} (hd : 0 < d)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (H : CentreComparison Λ d Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) :
    ∃ C ≥ 0, ∀ a ∈ Icc 0 d, ∀ s ∈ Icc 0 a,
      fluxMax (CentreExt.centreTriangle 0 d) r₁ (delta φ₁ φ₂) s a ≤
        C * scalarBulk (CentreExt.centreTriangle 0 d) r₁ (delta φ₁ φ₂) s a +
          sourceEnergy (CentreExt.centreTriangle 0 d) r₁ r₂ φ₂ s a := by
  obtain ⟨C, hC, hCb⟩ := gt18p_flux_le_bulk_source hd H
  refine ⟨C, hC, ?_⟩
  intro a ha s hs
  apply csSup_le
  · exact ⟨_, ⟨(0, 0), ⟨le_rfl, hs.1, le_rfl, ha.1⟩, rfl⟩⟩
  · rintro r ⟨p, hp, rfl⟩
    exact hCb a ha s hs p hp

/-- Graph node GT-18p#source-L2-gronwall-closure:
the total bulk energy is at most twice the width times the total flux supremum.
This is the monotonicity corollary of the source's finer integral-in-s estimate. -/
theorem gt18p_bulk_le_total_flux {Λ d a : ℝ} (hd : 0 < d)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (H : CentreComparison Λ d Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) (ha : a ∈ Icc 0 d) :
    scalarBulk (CentreExt.centreTriangle 0 d) r₁ (delta φ₁ φ₂) a a ≤
      2 * a * fluxMax (CentreExt.centreTriangle 0 d) r₁ (delta φ₁ φ₂) a a := by
  let D := CentreExt.centreTriangle 0 d
  let ψ := delta φ₁ φ₂
  let A := fun p => r₁ p * partialV D ψ p ^ 2
  let B := fun p => r₁ p * partialU D ψ p ^ 2
  let E := fluxMax D r₁ ψ a a
  have hψ : ContDiffOn ℝ 2 ψ D := H.left.2.2.2.2.1.sub H.right.2.2.2.2.1
  have hAc : ContinuousOn A D := H.left.2.2.2.1.continuousOn.mul
    ((contDiffOn_partialV (n := 1) hψ H.left.2.1).continuousOn.pow 2)
  have hBc : ContinuousOn B D := H.left.2.2.2.1.continuousOn.mul
    ((contDiffOn_partialU (n := 1) hψ H.left.2.1).continuousOn.pow 2)
  have hsub : CentreExt.centreTriangle 0 a ⊆ D := fun p hp => ⟨hp.1, hp.2.1, hp.2.2.trans ha.2⟩
  have hAp : ∀ p ∈ CentreExt.centreTriangle 0 a, 0 ≤ A p :=
    fun p hp => mul_nonneg (H.regular_left.radiusNonneg p (hsub hp)) (sq_nonneg _)
  have hBp : ∀ p ∈ CentreExt.centreTriangle 0 a, 0 ≤ B p :=
    fun p hp => mul_nonneg (H.regular_left.radiusNonneg p (hsub hp)) (sq_nonneg _)
  have hEp := (gt18p_fluxMax_bounds hd H ha ⟨ha.1, le_rfl⟩).2
  have hAi : (∫ u in 0..a, ∫ v in u..a, A (u, v)) ≤ a * E := by
    have hi := intervalIntegral.integral_mono_on (μ := volume) ha.1
      (past_inner_integrable ha.1 le_rfl (hAc.mono hsub)) intervalIntegrable_const
      (g := fun _ => E) (fun u hu => by
        have hB0 : 0 ≤ ∫ x in 0..u, B (x, a) :=
          intervalIntegral.integral_nonneg hu.1 (fun x hx => hBp (x, a) ⟨hx.1, hx.2.trans hu.2, le_rfl⟩)
        have hh := hEp (u, a) ⟨hu.1, hu.2, hu.2, le_rfl⟩
        change (∫ v in u..a, A (u, v)) + (∫ x in 0..u, B (x, a)) ≤ E at hh
        linarith only [hB0, hh])
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using hi
  have hBi : (∫ u in 0..a, ∫ v in u..a, B (u, v)) ≤ a * E := by
    rw [past_integral_swap ha.1 le_rfl (hBc.mono hsub)]
    have hi := intervalIntegral.integral_mono_on (μ := volume) ha.1
      ((continuousOn_past_slice ha.1 (hBc.mono hsub)).intervalIntegrable_of_Icc ha.1)
      intervalIntegrable_const (g := fun _ => E) (fun v hv => by
        rw [min_eq_right hv.2]
        have hh := hEp (v, v) ⟨hv.1, hv.2, le_rfl, hv.2⟩
        simpa only [weightedFlux, intervalIntegral.integral_same, zero_add] using hh)
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using hi
  have he : scalarBulk D r₁ ψ a a =
      (∫ u in 0..a, ∫ v in u..a, A (u, v)) + (∫ u in 0..a, ∫ v in u..a, B (u, v)) := by
    rw [← past_integral_add ha.1 le_rfl (hAc.mono hsub) (hBc.mono hsub)]
    unfold scalarBulk
    apply intervalIntegral.integral_congr
    intro u hu
    apply intervalIntegral.integral_congr
    intro v hv
    dsimp [A, B]
    ring
  rw [he]
  linarith only [hAi, hBi]

end CriticalCollapse.Gt18Fix.Analysis
