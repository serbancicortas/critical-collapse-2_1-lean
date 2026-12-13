module

public import CriticalCollapse.Proofs.Gt05b.LocalFactor
public import CriticalCollapse.Proofs.Gt05b.TriangleWave

@[expose] public section

namespace CriticalCollapse.Gt05b

open Set Filter Topology CentreExt DoubleNull

/-- Graph node GT-05#r-factorisation-wave-form:
the divided wave equation only needs factorisation on a relative neighbourhood
of the evaluation point. Every derivative remains within the original domain. -/
theorem gt05_waveEquation_divide_local {E : Set (ℝ × ℝ)} {f ψ R : ℝ × ℝ → ℝ}
    {q : ℝ × ℝ} (hq : q ∈ E) (hs : UniqueDiffWithinAt ℝ E q)
    (hR : DifferentiableWithinAt ℝ R E q)
    (hfac : f =ᶠ[𝓝[E] q] (fun p => p.1 * R p)) (hρ : q.1 ≠ 0) (hRn : R q ≠ 0)
    (hw : f q * (partialU E (partialU E ψ) q - partialV E (partialV E ψ) q) +
      partialU E f q * partialU E ψ q = partialV E f q * partialV E ψ q) :
    partialU E (partialU E ψ) q + (1 / q.1 + partialU E R q / R q) * partialU E ψ q =
      partialV E (partialV E ψ) q + (partialV E R q / R q) * partialV E ψ q := by
  have hval : f q = q.1 * R q := hfac.eq_of_nhdsWithin hq
  have hderiv := hfac.fderivWithin_eq (𝕜 := ℝ) hval
  have hu : partialU E f q = partialU E (fun p => p.1 * R p) q :=
    congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (1, 0)) hderiv
  have hv : partialV E f q = partialV E (fun p => p.1 * R p) q :=
    congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0, 1)) hderiv
  obtain ⟨hu', hv'⟩ := gt05_factorisation_derivatives
    (f := fun p => p.1 * R p) (fun _ _ => rfl) hq hs hR
  rw [hval, hu, hv, hu', hv'] at hw
  field_simp [hρ, hRn]
  nlinarith [hw]

/-- The displayed wave equation of, in the original
within-domain derivatives of the pulled-back fields. It is evaluated off the centre. -/
def WaveFormAt (D : Set (ℝ × ℝ)) (r φ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : Prop :=
  partialU (rhoTDomain D) (partialU (rhoTDomain D) (pullbackRhoT φ)) q +
      (1 / q.1 + partialU (rhoTDomain D) (radiusFactor D r) q / radiusFactor D r q) *
        partialU (rhoTDomain D) (pullbackRhoT φ) q =
    partialV (rhoTDomain D) (partialV (rhoTDomain D) (pullbackRhoT φ)) q +
      (partialV (rhoTDomain D) (radiusFactor D r) q / radiusFactor D r q) *
        partialV (rhoTDomain D) (pullbackRhoT φ) q

/-- Graph node GT-05#r-factorisation-wave-form:
on an arbitrary relatively open centre triangle, each centre point has a relative
neighbourhood with `R∈C^k`, `r=ρR` and the divided equation for `ρ>0`.
This supplies the centre-local source reading under s0 typing, without global
compactness, convexity, radial-star shape, or extra equation hypotheses. -/
theorem gt05_factorisationWaveForm_nearCentre {k : ℕ} {Λ a b t : ℝ}
    {U : Set (ℝ × ℝ)} (hab : a < b) (hU : IsOpen U)
    {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution k Λ (U ∩ centreTriangle a b) Ω2 r φ)
    (hRC : HasRegularCentreOn Λ (U ∩ centreTriangle a b) centerLine Ω2 r)
    (ht : (t, t) ∈ U ∩ centreTriangle a b) :
    let D := U ∩ centreTriangle a b
    ∃ V : Set (ℝ × ℝ), IsOpen V ∧ (0, t) ∈ V ∧
      ContDiffOn ℝ k (radiusFactor D r) (V ∩ rhoTDomain D) ∧
      EqOn (pullbackRhoT r) (fun q => q.1 * radiusFactor D r q) (V ∩ rhoTDomain D) ∧
      ∀ q ∈ V ∩ rhoTDomain D, 0 < q.1 → WaveFormAt D r φ q := by
  dsimp only
  let D := U ∩ centreTriangle a b
  let E := rhoTDomain D
  let W := rhoTInv ⁻¹' U
  let f := pullbackRhoT r
  have hW : IsOpen W := hU.preimage (by unfold rhoTInv; fun_prop)
  have hE : E = W ∩ Loc4.deltaJ a (b - a) := by
    change rhoTDomain (U ∩ centreTriangle a b) = W ∩ _
    rw [rhoTDomain, preimage_inter]
    exact congrArg (W ∩ ·) (gt05_rhoTDomain_centreTriangle a b)
  have hp : (0, t) ∈ W ∩ Loc4.deltaJ a (b - a) := by
    rw [← hE]
    simpa [E, D, rhoTDomain, rhoTInv] using ht
  have hf : ContDiffOn ℝ (k + 1 : ℕ) f (W ∩ Loc4.deltaJ a (b - a)) := by
    rw [← hE]
    exact contDiffOn_pullbackRhoT hsol.2.2.2.1
  have hz : ∀ s, (0, s) ∈ W ∩ Loc4.deltaJ a (b - a) → f (0, s) = 0 := by
    intro s hs
    rw [← hE] at hs
    have hsD : (s, s) ∈ D := by simpa [E, D, rhoTDomain, rhoTInv] using hs
    simpa [f, pullbackRhoT_apply, rhoTInv_zero] using hRC.1 (s, s) ⟨hsD, rfl⟩
  have hn := gt05_factorisation_nearCentre (show 0 < b - a by linarith) hW hf hz hp
  rw [← hE] at hn
  obtain ⟨V, hV, htV, hreg, hlocal, hfac⟩ := hn
  refine ⟨V, hV, htV, hreg, hfac, fun q hq hρ => ?_⟩
  have hqE : q ∈ E := hq.2
  have hfacNear : f =ᶠ[𝓝[E] q] (fun p => p.1 * radiusFactor D r p) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hq.1),
      self_mem_nhdsWithin] with p hpV hpE
    exact hfac ⟨hpV, hpE⟩
  have hR : DifferentiableWithinAt ℝ (radiusFactor D r) E q :=
    (hlocal q hq).differentiableWithinAt
      (by exact_mod_cast (by have := hsol.1; omega : k ≠ 0))
  have hnΓ : rhoTInv q ∉ centerLine := by
    intro he
    change q.2 - q.1 = q.2 + q.1 at he
    linarith
  have hpos : 0 < f q := hRC.2.1 _ ⟨hqE, hnΓ⟩
  have hRn : radiusFactor D r q ≠ 0 := by
    intro he
    have hf0 : f q = 0 := calc
      f q = q.1 * radiusFactor D r q := hfac hq
      _ = 0 := by rw [he, mul_zero]
    exact (ne_of_gt hpos) hf0
  exact gt05_waveEquation_divide_local hqE (uniqueDiffOn_rhoTDomain hsol.2.1 q hqE)
    hR hfacNear hρ.ne' hRn (gt05_waveEquation_rhoT hsol hqE
      (GT03.mem_closure_interior_centreTriangle hab hU hqE))

/-- Graph node GT-05#r-factorisation-wave-form:
the centre values for an arbitrary s0 domain: `R∈C^k` at the centre,
`R=2a>0`, `Rρ=½rρρ=0`, and `φρ=0`. The geometry is discharged from
relative openness of the triangle. -/
theorem gt05_factorisationWaveForm_atCentre {k : ℕ} {Λ a b t : ℝ}
    {U : Set (ℝ × ℝ)} (hab : a < b) (hU : IsOpen U)
    {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution k Λ (U ∩ centreTriangle a b) Ω2 r φ)
    (hRC : HasRegularCentreOn Λ (U ∩ centreTriangle a b) centerLine Ω2 r)
    (ht : (t, t) ∈ U ∩ centreTriangle a b) :
    let D := U ∩ centreTriangle a b
    ContDiffWithinAt ℝ k (radiusFactor D r) (rhoTDomain D) (0, t) ∧
    radiusFactor D r (0, t) = 2 * partialV D r (t, t) ∧
    0 < radiusFactor D r (0, t) ∧
    partialU (rhoTDomain D) (radiusFactor D r) (0, t) =
      (1 / 2 : ℝ) * partialU (rhoTDomain D)
        (partialU (rhoTDomain D) (pullbackRhoT r)) (0, t) ∧
    partialU (rhoTDomain D) (radiusFactor D r) (0, t) = 0 ∧
    partialU (rhoTDomain D) (pullbackRhoT φ) (0, t) = 0 := by
  dsimp only
  let D := U ∩ centreTriangle a b
  let E := rhoTDomain D
  let W := rhoTInv ⁻¹' U
  have hW : IsOpen W := hU.preimage (by unfold rhoTInv; fun_prop)
  have hE : E = W ∩ Loc4.deltaJ a (b - a) := by
    change rhoTDomain (U ∩ centreTriangle a b) = W ∩ _
    rw [rhoTDomain, preimage_inter]
    exact congrArg (W ∩ ·) (gt05_rhoTDomain_centreTriangle a b)
  have hs : UniqueDiffOn ℝ E := uniqueDiffOn_rhoTDomain hsol.2.1
  have hseg := BPIds2.gt04_segments_inter_centreTriangle hab hU
  have h := gt34_regularCentre_of_solution hsol (fun _ hp => hp.2.2.1) hseg hRC
  have htE : (0, t) ∈ E := by simpa [E, D, rhoTDomain, rhoTInv] using ht
  have hf : ContDiffOn ℝ (k + 1 : ℕ) (pullbackRhoT r) E :=
    contDiffOn_pullbackRhoT hsol.2.2.2.1
  have hf2 : ContDiffOn ℝ 2 (pullbackRhoT r) E := contDiffOn_pullbackRhoT h.radiusRegular
  have hreg : ContDiffWithinAt ℝ k (radiusFactor D r) E (0, t) := by
    have hh := gt05_radialFactor_contDiffWithinAt_centre
      (show 0 < b - a by linarith) hW (hE ▸ hf) (hE ▸ htE)
    simpa only [← hE, radiusFactor, E] using hh
  have hd : partialU E (radiusFactor D r) (0, t) =
      (1 / 2 : ℝ) * partialU E (partialU E (pullbackRhoT r)) (0, t) := by
    have hh := gt05_radialFactor_centreDerivative_local (show 0 < b - a by linarith)
      hW (hE ▸ hs) (hE ▸ hf2) (hE ▸ htE)
    simpa only [← hE, radiusFactor, E] using hh
  have hv : radiusFactor D r (0, t) = 2 * partialV D r (t, t) := by
    rw [radiusFactor, gt05_radialFactor_centre,
      partialU_pullbackRhoT (hs _ htE)
        (by simpa [rhoTInv_zero] using (h.radiusRegular.differentiableOn (by norm_num) _ ht)),
      rhoTInv_zero]
    exact (BPIds2.gt04_centre_firstOrder h ht).2.2.2.1
  have hpi := GT03.mem_closure_interior_centreTriangle hab hU ht
  have hj := BPIds2.gt04_centre_secondOrder h ht hpi
  have hm := DoubleNull.partialU_partialV_comm h.radiusRegular h.uniqueDiff ht hpi
  have hsecond : partialU E (partialU E (pullbackRhoT r)) (0, t) = 0 := by
    rw [partialU_partialU_pullbackRhoT h.uniqueDiff h.radiusRegular htE,
      rhoTInv_zero, ← hm, hj.1, hj.2]
    ring
  refine ⟨hreg, hv, ?_, hd, ?_, ?_⟩
  · rw [hv]
    exact mul_pos (by norm_num) (BPIds2.gt04_centre_firstOrder h ht).2.1
  · rw [hd, hsecond, mul_zero]
  · rw [partialU_pullbackRhoT (hs _ htE)
      (by simpa [rhoTInv_zero] using (h.scalarRegular.differentiableOn one_ne_zero _ ht)),
      rhoTInv_zero, BPIds2.gt04_centre_scalarParity h ht]
    ring

/-- The centre-local reading of GT-05#r-factorisation-wave-form,
: centre coefficients plus a punctured neighbourhood
for the divided equation. The `1/ρ` equation is deliberately not evaluated at `ρ=0`. -/
structure CentreLocalWaveForm (k : ℕ) (D : Set (ℝ × ℝ))
    (r φ : ℝ × ℝ → ℝ) (t : ℝ) : Prop where
  regularFactor : ContDiffWithinAt ℝ k (radiusFactor D r) (rhoTDomain D) (0, t)
  centreValue : radiusFactor D r (0, t) = 2 * partialV D r (t, t)
  centrePositive : 0 < radiusFactor D r (0, t)
  centreDerivative : partialU (rhoTDomain D) (radiusFactor D r) (0, t) =
    (1 / 2 : ℝ) * partialU (rhoTDomain D)
      (partialU (rhoTDomain D) (pullbackRhoT r)) (0, t)
  centreDerivativeZero : partialU (rhoTDomain D) (radiusFactor D r) (0, t) = 0
  scalarParity : partialU (rhoTDomain D) (pullbackRhoT φ) (0, t) = 0
  neighbourhood : ∃ V : Set (ℝ × ℝ), IsOpen V ∧ (0, t) ∈ V ∧
    ContDiffOn ℝ k (radiusFactor D r) (V ∩ rhoTDomain D) ∧
    EqOn (pullbackRhoT r) (fun q => q.1 * radiusFactor D r q) (V ∩ rhoTDomain D) ∧
    ∀ q ∈ V ∩ rhoTDomain D, 0 < q.1 → WaveFormAt D r φ q

/-- Graph node GT-05#r-factorisation-wave-form,
complete centre-local s0 formulation: all coefficient and factorisation conclusions,
with the wave equation on the punctured neighbourhood where division is valid. -/
theorem gt05_factorisationWaveForm_s0 {k : ℕ} {Λ a b t : ℝ}
    {U : Set (ℝ × ℝ)} (hab : a < b) (hU : IsOpen U)
    {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution k Λ (U ∩ centreTriangle a b) Ω2 r φ)
    (hRC : HasRegularCentreOn Λ (U ∩ centreTriangle a b) centerLine Ω2 r)
    (ht : (t, t) ∈ U ∩ centreTriangle a b) :
    CentreLocalWaveForm k (U ∩ centreTriangle a b) r φ t := by
  obtain ⟨hreg, hv, hpos, hd, hd0, hφ⟩ :=
    gt05_factorisationWaveForm_atCentre hab hU hsol hRC ht
  exact ⟨hreg, hv, hpos, hd, hd0, hφ,
    gt05_factorisationWaveForm_nearCentre hab hU hsol hRC ht⟩

end CriticalCollapse.Gt05b
