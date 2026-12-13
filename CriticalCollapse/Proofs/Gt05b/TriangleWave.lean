module

public import CriticalCollapse.Proofs.Gt05b.WaveForm
public import CriticalCollapse.Proofs.Gt05b.GaugeBack
public import CriticalCollapse.Proofs.BPIds2.Geometry

@[expose] public section

namespace CriticalCollapse.Gt05b

open Set CentreExt DoubleNull

/-- The fixed source integral `R` for a radius in null coordinates,
, with coordinate order `(ρ,t)`. -/
noncomputable def radiusFactor (D : Set (ℝ × ℝ)) (r : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  radialFactor (rhoTDomain D) (pullbackRhoT r)

/-- The conclusions of GT-05#r-factorisation-wave-form,. Derivatives use the frozen operators on the pulled-back domain.
The divided equation is asserted off the centre, where RC makes its denominators nonzero. -/
structure FactorisationWaveForm (k : ℕ) (D : Set (ℝ × ℝ))
    (r φ : ℝ × ℝ → ℝ) : Prop where
  regularFactor : ContDiffOn ℝ k (radiusFactor D r) (rhoTDomain D)
  factorisation : ∀ q ∈ rhoTDomain D, pullbackRhoT r q = q.1 * radiusFactor D r q
  centreValue : ∀ t, (t, t) ∈ D → radiusFactor D r (0, t) = 2 * partialV D r (t, t)
  centreDerivative : ∀ t, (t, t) ∈ D →
    partialU (rhoTDomain D) (radiusFactor D r) (0, t) =
      (1 / 2 : ℝ) * partialU (rhoTDomain D)
        (partialU (rhoTDomain D) (pullbackRhoT r)) (0, t)
  centreSecondZero : ∀ t, (t, t) ∈ D →
    partialU (rhoTDomain D) (partialU (rhoTDomain D) (pullbackRhoT r)) (0, t) = 0
  scalarParity : ∀ t, (t, t) ∈ D → partialU (rhoTDomain D) (pullbackRhoT φ) (0, t) = 0
  waveForm : ∀ q ∈ rhoTDomain D, 0 < q.1 →
    partialU (rhoTDomain D) (partialU (rhoTDomain D) (pullbackRhoT φ)) q +
        (1 / q.1 + partialU (rhoTDomain D) (radiusFactor D r) q / radiusFactor D r q) *
          partialU (rhoTDomain D) (pullbackRhoT φ) q =
      partialV (rhoTDomain D) (partialV (rhoTDomain D) (pullbackRhoT φ)) q +
        (partialV (rhoTDomain D) (radiusFactor D r) q / radiusFactor D r q) *
          partialV (rhoTDomain D) (pullbackRhoT φ) q

/-- Graph node GT-05#r-factorisation-wave-form,
complete calculation on a compact convex radial patch. The geometric assumptions
are displayed because they are not explicit in the unrestricted node contract.
The triangle theorem below discharges all of them. -/
theorem gt05_factorisationWaveForm_on_radialPatch {k : ℕ} {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution k Λ D Ω2 r φ)
    (h : BPIds2.RegularCentre Λ D Ω2 r φ)
    (hRC : HasRegularCentreOn Λ D centerLine Ω2 r)
    (hc : IsCompact (rhoTDomain D)) (hv : Convex ℝ (rhoTDomain D))
    (hstar : Loc4b.RhoStar (rhoTDomain D))
    (hint : D ⊆ closure (interior D)) : FactorisationWaveForm k D r φ := by
  let E := rhoTDomain D
  let f := pullbackRhoT r
  let ψ := pullbackRhoT φ
  have hs : UniqueDiffOn ℝ E := uniqueDiffOn_rhoTDomain h.uniqueDiff
  have hr : ContDiffOn ℝ (k + 1 : ℕ) f E := contDiffOn_pullbackRhoT hsol.2.2.2.1
  have hr2 : ContDiffOn ℝ 2 r D := h.radiusRegular
  have hf2 : ContDiffOn ℝ 2 f E := contDiffOn_pullbackRhoT hr2
  have hz : ∀ t, (0, t) ∈ E → f (0, t) = 0 := by
    intro t ht
    have ht' : (t, t) ∈ D := by simpa [E, rhoTDomain, rhoTInv] using ht
    simpa [f, pullbackRhoT_apply, rhoTInv_zero] using h.radiusZero t ht'
  have hfac : EqOn f (fun q => q.1 * radiusFactor D r q) E :=
    fun q hq => gt05_factorisation_on_radialDomain hs hstar
      (hf2.of_le (by norm_num)) hz hq
  have hreg : ContDiffOn ℝ k (radiusFactor D r) E :=
    gt05_radialFactor_contDiffOn hc hv hstar hs hr
  refine ⟨hreg, hfac, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have htE : (0, t) ∈ E := by simpa [E, rhoTDomain, rhoTInv] using ht
    rw [radiusFactor, gt05_radialFactor_centre,
      partialU_pullbackRhoT (hs _ htE)
        (by simpa [rhoTInv_zero] using (hr2.differentiableOn (by norm_num) _ ht)),
      rhoTInv_zero]
    exact (BPIds2.gt04_centre_firstOrder h ht).2.2.2.1
  · intro t ht
    exact gt05_radialFactor_centreDerivative hc hv hstar hs hf2
      (by simpa [E, rhoTDomain, rhoTInv] using ht)
  · intro t ht
    have htE : (0, t) ∈ E := by simpa [E, rhoTDomain, rhoTInv] using ht
    have hj := BPIds2.gt04_centre_secondOrder h ht (hint ht)
    have hm := DoubleNull.partialU_partialV_comm hr2 h.uniqueDiff ht (hint ht)
    rw [partialU_partialU_pullbackRhoT h.uniqueDiff hr2 htE, rhoTInv_zero,
      ← hm, hj.1, hj.2]
    ring
  · intro t ht
    have htE : (0, t) ∈ E := by simpa [E, rhoTDomain, rhoTInv] using ht
    rw [partialU_pullbackRhoT (hs _ htE)
      (by simpa [rhoTInv_zero] using (h.scalarRegular.differentiableOn one_ne_zero _ ht)),
      rhoTInv_zero, BPIds2.gt04_centre_scalarParity h ht]
    ring
  · intro q hq hρ
    have hp : rhoTInv q ∈ D := hq
    have hnΓ : rhoTInv q ∉ centerLine := by
      intro he
      change q.2 - q.1 = q.2 + q.1 at he
      linarith
    have hfp : 0 < f q := hRC.2.1 _ ⟨hp, hnΓ⟩
    have hRn : radiusFactor D r q ≠ 0 := by
      intro he
      have hf0 : f q = 0 := calc
        f q = q.1 * radiusFactor D r q := hfac hq
        _ = 0 := by rw [he, mul_zero]
      exact (ne_of_gt hfp) hf0
    exact gt05_waveEquation_divide hfac hq (hs q hq)
      (hreg.differentiableOn (by exact_mod_cast (by have := hsol.1; omega : k ≠ 0)) q hq)
      hρ.ne' hRn (gt05_waveEquation_rhoT hsol hq (hint hp))

/-- Graph node GT-05#r-factorisation-wave-form:
the pulled-back closed centre triangle is the landed radial triangle `Δ_J`. -/
theorem gt05_rhoTDomain_centreTriangle (a b : ℝ) :
    rhoTDomain (centreTriangle a b) = Loc4.deltaJ a (b - a) := by
  ext q
  simp only [rhoTDomain, mem_preimage, centreTriangle, rhoTInv, Loc4.deltaJ,
    mem_ofPred_eq]
  constructor
  · rintro ⟨ha, hρ, hb⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨hρ, -, ha, hb⟩
    exact ⟨by linarith, by linarith, by linarith⟩

/-- Graph node GT-05#r-factorisation-wave-form:
the full factorisation, `C^k` regularity, centre values/parity and divided wave
formula for every `C^k` regular-centre solution on a closed centre triangle.
All and radial-patch geometry is proved here, not assumed. -/
theorem gt05_factorisationWaveForm_centreTriangle {k : ℕ} {Λ a b : ℝ}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hab : a < b)
    (hsol : IsDoubleNullSolution k Λ (centreTriangle a b) Ω2 r φ)
    (hRC : HasRegularCentreOn Λ (centreTriangle a b) centerLine Ω2 r) :
    FactorisationWaveForm k (centreTriangle a b) r φ := by
  have hseg : BPIds2.HasCentreSegments (centreTriangle a b) := by
    simpa using BPIds2.gt04_segments_inter_centreTriangle hab isOpen_univ
  have h := gt34_regularCentre_of_solution hsol (fun _ hp => hp.2.1) hseg hRC
  apply gt05_factorisationWaveForm_on_radialPatch hsol h hRC
  · rw [gt05_rhoTDomain_centreTriangle]
    exact Loc4b.isCompact_deltaJ a (b - a)
  · rw [gt05_rhoTDomain_centreTriangle]
    exact Loc4.convex_deltaJ a (b - a)
  · rw [gt05_rhoTDomain_centreTriangle]
    exact Loc4b.rhoStar_deltaJ a (b - a)
  · exact fun _ hp => mem_closure_interior_centreTriangle hab hp

end CriticalCollapse.Gt05b
