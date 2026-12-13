module

public import CriticalCollapse.Proofs.Prio8.ClippedFunctionals
public import CriticalCollapse.Proofs.Ria279.ClippedEpsDomainSeven

@[expose] public section
namespace CriticalCollapse.Prio8
open Set Geom NCData Ria279 Riabc272 CentreExt

/-- Graph node R63B-3, continuation geometry (RR-63B-STEPS L129,L162–166):
every backward-past subset of the mixed ambient domain is closed under
the literal clipped source past. -/
theorem r63b3_mixedPast_clipped {S : Set (ℝ × ℝ)} {uIn seam X₂ : ℝ}
    (hS : IsBPast (kM uIn seam X₂) S) :
    ∀ p ∈ S, clippedDelta7 p.1 p.2 seam ⊆ S := by
  intro p hp q hq
  have hpK := hS.1 hp
  have hqK : q ∈ kM uIn seam X₂ :=
    ⟨hpK.1.trans hq.1,(le_min_iff.mp hq.2.1).2,
      (le_min_iff.mp hq.2.1).1,hq.2.2.trans hpK.2.2.2⟩
  exact hS.2 p hp q hqK ⟨hq.1,hq.2.2⟩

/-- Graph node R63B-3, continuity on bootstrap pieces (RR-63B-STEPS
L162–166; F-RIA-2): the clipped truncated functionals are continuous on
every negative-time mixed backward-past solution piece. The required
null-segment containment is derived from the backward-past property. -/
theorem r63b3_clippedFunctionals_continuous_mixedPast {D S : Set (ℝ × ℝ)} {k : ℕ}
    {Λ c uIn seam X₂ : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution k Λ D Ω r φ)
    (hd : HasCenterData D (phiCenterLog c) Ω r φ)
    (hSD : S ⊆ D) (hD0 : D ⊆ GarfExact.D0)
    (hS : IsBPast (kM uIn seam X₂) S) :
    ∀ i, ContinuousOn (clippedBootstrapQ c seam D Ω r φ i) S := by
  exact r63b3_clippedFunctionals_continuous hs hd hSD hD0
    (fun p hp => le_min (hS.1 hp).2.2.1 (hS.1 hp).2.1)
    (r63b3_mixedPast_clipped hS)

/-- Graph node R63B-3, compact target (RR-63B-STEPS L129,L162–166):
the entire actual epsilon region, with its centre and seam included, is
compact. No field, bootstrap or cone admissibility assumption is needed. -/
theorem r63b3_sourceRegion_compact (uIn seam c Λ eps : ℝ) :
    IsCompact (regionIEps uIn seam c Λ eps) := by
  have hv : ∀ u, vCurveEps c Λ eps u ≤ 0 := by
    intro u
    unfold vCurveEps
    rw [neg_mul,neg_mul]
    exact neg_nonpos.mpr (mul_nonneg (mul_nonneg
      (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (abs_nonneg _) _))
      (Real.rpow_nonneg (abs_nonneg _) _))
  have hpow : 0 ≤ 1+alphaEps c eps/(cEps c eps)^2 := by
    have ha : 0 ≤ alphaEps c eps := by unfold alphaEps; positivity
    positivity
  have hcurve : Continuous (vCurveEps c Λ eps) := by
    unfold vCurveEps
    exact continuous_const.mul (continuous_abs.rpow_const (fun _ => Or.inr hpow))
  have he : regionIEps uIn seam c Λ eps = kM uIn seam 0 ∩
      {p : ℝ × ℝ | p.2 ≤ vCurveEps c Λ eps p.1} := by
    ext p
    constructor
    · intro hp
      exact ⟨⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans (hv _)⟩,hp.2.2.2⟩
    · rintro ⟨hp,hc⟩
      exact ⟨hp.1,hp.2.1,hp.2.2.1,hc⟩
  rw [he]
  exact (isCompact_kM uIn seam 0).inter_right
    (isClosed_le continuous_snd (hcurve.comp continuous_fst))

/-- Graph node R63B-3, backward-past target (RR-63B-STEPS L129,
L162–166): the actual epsilon region is backward-past in the mixed
ambient domain. Its increasing upper curve supplies all clipped pasts. -/
theorem r63b3_sourceRegion_past {uIn seam c Λ eps : ℝ} (hseam : seam < 0) :
    IsBPast (kM uIn seam 0) (regionIEps uIn seam c Λ eps) := by
  have hv : ∀ u, vCurveEps c Λ eps u ≤ 0 := by
    intro u
    unfold vCurveEps
    rw [neg_mul,neg_mul]
    exact neg_nonpos.mpr (mul_nonneg (mul_nonneg
      (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (abs_nonneg _) _))
      (Real.rpow_nonneg (abs_nonneg _) _))
  refine ⟨fun p hp => ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans (hv _)⟩,?_⟩
  intro p hp q hqK hqp
  exact r63b3srcClipped_epsContainment7 hseam hp
    ⟨hqp.1,le_min hqK.2.2.1 hqK.2.1,hqp.2⟩

end CriticalCollapse.Prio8
