module

public import CriticalCollapse.Proofs.Model2.Displays
public import CriticalCollapse.Proofs.DoubleNull.Calculus

@[expose] public section

namespace CriticalCollapse
namespace Ident

open Model2

private lemma partialV_log_of_pos {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hD : UniqueDiffWithinAt ℝ D p) (hf : DifferentiableWithinAt ℝ f D p) (hp : f p ≠ 0) :
    partialV D (fun q => Real.log (f q)) p = partialV D f p / f p := by
  have h := (Real.hasDerivAt_log hp).comp_hasFDerivWithinAt p hf.hasFDerivWithinAt
  have hv := h.fderivWithin hD
  have hv' := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0, 1)) hv
  simpa [partialV, div_eq_mul_inv, mul_comm, Function.comp_def] using hv'

/-- First equality of graph node P:dv-log-gamma (main-2026-12-04.tex L.790-L793), without the
`r p ≥ 0` hypothesis (which is needed only for the `θ² ∂ᵥr` form). Auxiliary export of
`pDvLogGamma`. -/
theorem pDvLogGamma_fst {k : ℕ} {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution k Λ D Ω2 r φ) {p : ℝ × ℝ} (hp : p ∈ D)
    (hrv : partialV D r p ≠ 0) :
    partialV D (fun q => Real.log (renormLapse D Ω2 r q)) p =
      r p * (partialV D φ p) ^ 2 / partialV D r p := by
  have hD := hsol.2.1
  have hΩ : ContDiffOn ℝ 1 Ω2 D := hsol.2.2.1.of_le (by have hk := hsol.1; norm_cast at hk ⊢; omega)
  have hr : ContDiffOn ℝ 2 r D := hsol.2.2.2.1.of_le (by have hk := hsol.1; norm_cast at hk ⊢; omega)
  have hΩpos := hsol.2.2.2.2.2.1 p hp
  have hΩdiff : DifferentiableWithinAt ℝ Ω2 D p :=
    (hΩ.differentiableOn (by norm_num)) p hp
  have hrdiff : DifferentiableWithinAt ℝ (partialV D r) D p :=
    DoubleNull.differentiableWithinAt_partialV hr hD hp
  have hγdiff : DifferentiableWithinAt ℝ (renormLapse D Ω2 r) D p := by
    have hinvfun : DifferentiableWithinAt ℝ (fun q => (partialV D r q)⁻¹) D p :=
      hrdiff.inv hrv
    have hmul : DifferentiableWithinAt ℝ
        (fun q => Ω2 q * (partialV D r q)⁻¹) D p := by fun_prop
    change DifferentiableWithinAt ℝ (fun q => Ω2 q / partialV D r q) D p
    simpa [div_eq_mul_inv] using hmul
  have hγne : renormLapse D Ω2 r p ≠ 0 := by
    unfold renormLapse
    exact div_ne_zero (ne_of_gt hΩpos) hrv
  have hlog := partialV_log_of_pos (hD p hp) hγdiff hγne
  have hinv : partialV D (fun q => (renormLapse D Ω2 r q)⁻¹) p =
      -(renormLapse D Ω2 r p)⁻¹ ^ 2 * partialV D (renormLapse D Ω2 r) p := by
    have hc := (hasFDerivAt_inv' hγne).comp_hasFDerivWithinAt p hγdiff.hasFDerivWithinAt
    have hv := hc.fderivWithin (hD p hp)
    have hv' := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0, 1)) hv
    simpa [partialV, Function.comp_def, pow_two,
      mul_comm, mul_left_comm, mul_assoc] using hv'
  have heq : (fun q => (renormLapse D Ω2 r q)⁻¹) =
      (fun q => (Ω2 q)⁻¹ * partialV D r q) := by
    funext q
    by_cases hq : partialV D r q = 0
    · simp [renormLapse, hq]
    · simp [renormLapse, div_eq_mul_inv, mul_comm]
  rcases hsol.2.2.2.2.2.2 p hp with ⟨_, _, _, _, hray⟩
  have hR : partialV D (fun q => (renormLapse D Ω2 r q)⁻¹) p =
      -((Ω2 p)⁻¹ * r p * (partialV D φ p) ^ 2) := by
    rw [heq]
    exact hray
  rw [hlog]
  rw [hinv] at hR
  unfold renormLapse at hR ⊢
  field_simp [hrv, ne_of_gt hΩpos] at hR ⊢
  nlinarith [hR]

/-- Graph node P:dv-log-gamma (main-2026-12-04.tex L.790-L793): Ray v gives the
within-domain derivative of the renormalized lapse, with its two stated algebraic forms. -/
theorem pDvLogGamma {k : ℕ} {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution k Λ D Ω2 r φ) {p : ℝ × ℝ} (hp : p ∈ D)
    (hrv : partialV D r p ≠ 0) (hr0 : 0 ≤ r p) :
    partialV D (fun q => Real.log (renormLapse D Ω2 r q)) p =
      r p * (partialV D φ p) ^ 2 / partialV D r p ∧
    r p * (partialV D φ p) ^ 2 / partialV D r p =
      (renormDvPhi D r φ p) ^ 2 * partialV D r p := by
  refine ⟨pDvLogGamma_fst hsol hp hrv, ?_⟩
  unfold renormDvPhi
  field_simp [hrv]
  rw [Real.sq_sqrt hr0]
  ring

/-- Graph node W2:dv-log-gamma (wcc.tex L.554-L556), the same pointwise identity as
`pDvLogGamma`. -/
theorem w2DvLogGamma {k : ℕ} {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution k Λ D Ω2 r φ) {p : ℝ × ℝ} (hp : p ∈ D)
    (hrv : partialV D r p ≠ 0) (hr0 : 0 ≤ r p) :
    partialV D (fun q => Real.log (renormLapse D Ω2 r q)) p =
      r p * (partialV D φ p) ^ 2 / partialV D r p ∧
    r p * (partialV D φ p) ^ 2 / partialV D r p =
      (renormDvPhi D r φ p) ^ 2 * partialV D r p :=
  pDvLogGamma hsol hp hrv hr0

end Ident
end CriticalCollapse
