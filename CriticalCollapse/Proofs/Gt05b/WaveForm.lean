module

public import CriticalCollapse.Proofs.Gt05b.RadialFactor
public import CriticalCollapse.Model.IsDoubleNullSolution

@[expose] public section

namespace CriticalCollapse.Gt05b

open Set CentreExt DoubleNull

/-- Graph node GT-05#r-factorisation-wave-form:
the frozen scalar wave equation in `(ρ,t)`, before division. Only `C²` and the
pointwise closure-interior condition are used. -/
theorem gt05_waveEquation_rhoT {k : ℕ} {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (h : IsDoubleNullSolution k Λ D Ω2 r φ)
    {q : ℝ × ℝ} (hq : q ∈ rhoTDomain D)
    (hqi : rhoTInv q ∈ closure (interior D)) :
    let E := rhoTDomain D
    let f := pullbackRhoT r
    let ψ := pullbackRhoT φ
    f q * (partialU E (partialU E ψ) q - partialV E (partialV E ψ) q) +
      partialU E f q * partialU E ψ q = partialV E f q * partialV E ψ q := by
  dsimp only
  have hr2 : ContDiffOn ℝ 2 r D := h.2.2.2.1.of_le
    (by exact_mod_cast (by have := h.1; omega : 2 ≤ k + 1))
  have hφ2 : ContDiffOn ℝ 2 φ D := h.2.2.2.2.1.of_le
    (by exact_mod_cast h.1)
  have hE := uniqueDiffOn_rhoTDomain h.2.1
  have hp : rhoTInv q ∈ D := hq
  have hdR := hr2.differentiableOn (by norm_num) _ hp
  have hdφ := hφ2.differentiableOn (by norm_num) _ hp
  rw [waveOp_pullbackRhoT h.2.1 hφ2 hq hqi,
    partialU_pullbackRhoT (hE q hq) hdR,
    partialU_pullbackRhoT (hE q hq) hdφ,
    partialV_pullbackRhoT (hE q hq) hdR,
    partialV_pullbackRhoT (hE q hq) hdφ]
  simp only [pullbackRhoT_apply]
  linear_combination (-2 : ℝ) * (h.2.2.2.2.2.2 _ hp).1

/-- Graph node GT-05#r-factorisation-wave-form:
a factorisation `f=ρR` expands the actual within-domain first derivatives as
`fρ=R+ρRρ` and `ft=ρRt`. -/
theorem gt05_factorisation_derivatives {E : Set (ℝ × ℝ)} {f R : ℝ × ℝ → ℝ}
    (hfac : EqOn f (fun p => p.1 * R p) E) {q : ℝ × ℝ} (hq : q ∈ E)
    (hs : UniqueDiffWithinAt ℝ E q) (hR : DifferentiableWithinAt ℝ R E q) :
    partialU E f q = R q + q.1 * partialU E R q ∧
    partialV E f q = q.1 * partialV E R q := by
  have hfstU : partialU E Prod.fst q = 1 :=
    by rw [partialU_eq_of_hasFDerivWithinAt hasFDerivWithinAt_fst hs]; simp
  have hfstV : partialV E Prod.fst q = 0 :=
    by rw [partialV_eq_of_hasFDerivWithinAt hasFDerivWithinAt_fst hs]; simp
  constructor
  · rw [DoubleNull.partialU_congr hfac hq,
      DoubleNull.partialU_mul hs differentiableWithinAt_fst hR, hfstU]
    ring
  · rw [DoubleNull.partialV_congr hfac hq,
      DoubleNull.partialV_mul hs differentiableWithinAt_fst hR, hfstV]
    ring

/-- Graph node GT-05#r-factorisation-wave-form:
the final divided scalar equation, as an algebraic consequence of the multiplied
wave identity and the actual within-domain factorisation derivatives. This helper
makes the nonzero denominators explicit; RC supplies them off the centre. -/
theorem gt05_waveEquation_divide {E : Set (ℝ × ℝ)} {f ψ R : ℝ × ℝ → ℝ}
    (hfac : EqOn f (fun p => p.1 * R p) E) {q : ℝ × ℝ} (hq : q ∈ E)
    (hs : UniqueDiffWithinAt ℝ E q) (hR : DifferentiableWithinAt ℝ R E q)
    (hρ : q.1 ≠ 0) (hRn : R q ≠ 0)
    (hw : f q * (partialU E (partialU E ψ) q - partialV E (partialV E ψ) q) +
      partialU E f q * partialU E ψ q = partialV E f q * partialV E ψ q) :
    partialU E (partialU E ψ) q +
        (1 / q.1 + partialU E R q / R q) * partialU E ψ q =
      partialV E (partialV E ψ) q + (partialV E R q / R q) * partialV E ψ q := by
  obtain ⟨hu, hv⟩ := gt05_factorisation_derivatives hfac hq hs hR
  rw [hfac hq, hu, hv] at hw
  field_simp [hρ, hRn]
  nlinarith [hw]

end CriticalCollapse.Gt05b
