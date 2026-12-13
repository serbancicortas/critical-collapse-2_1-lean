module

public import CriticalCollapse.Proofs.O2Chain.Algebra
public import CriticalCollapse.Proofs.Ident.DvLogGamma

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set

/-- Graph nodes O2-RI-L1 and O2-J2, regularity helper (RR-O2 §3.1, §3.4):
the logarithmic renormalized lapse is differentiable within the actual C²
solution domain whenever the outgoing radius derivative is nonzero. -/
theorem o2RiL1_logLapse_differentiable
    {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hSol : IsDoubleNullSolution 2 Λ D Ω2 r φ) (hp : p ∈ D)
    (hvr : partialV D r p ≠ 0) :
    DifferentiableWithinAt ℝ (fun q => Real.log (Model2.renormLapse D Ω2 r q)) D p := by
  have hΩ : DifferentiableWithinAt ℝ Ω2 D p :=
    hSol.2.2.1.differentiableOn (by norm_num) p hp
  have hrv : DifferentiableWithinAt ℝ (partialV D r) D p :=
    DoubleNull.differentiableWithinAt_partialV
      (hSol.2.2.2.1.of_le (by norm_num)) hSol.2.1 hp
  have hγ : DifferentiableWithinAt ℝ (Model2.renormLapse D Ω2 r) D p := by
    change DifferentiableWithinAt ℝ (fun q => Ω2 q / partialV D r q) D p
    have hmul : DifferentiableWithinAt ℝ (fun q => Ω2 q * (partialV D r q)⁻¹) D p := by
      fun_prop
    simpa only [div_eq_mul_inv] using hmul
  exact hγ.log (div_ne_zero (hSol.2.2.2.2.2.1 p hp).ne' hvr)

/-- Graph node O2-J2, source-system helper (RR-O2 §3.1, O2-4): the exact
printed-bracket cancellation for two genuine C² double-null solutions, including
points on the boundary of their shared domain. No derivative identity is added
as an assumption. -/
theorem o2J2_bracket_of_solutions
    {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ Ω2e re φe : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hSol : IsDoubleNullSolution 2 Λ D Ω2 r φ)
    (hSole : IsDoubleNullSolution 2 Λ D Ω2e re φe) (hp : p ∈ D)
    (hvr : partialV D r p ≠ 0) (hvre : partialV D re p ≠ 0) (c ε : ℝ) :
    let γ := Model2.renormLapse D Ω2 r
    let γe := Model2.renormLapse D Ω2e re
    (partialV D (fun q => Real.log (γe q)) p - ((1 - ε) * c) ^ 2 / |p.2|) -
        (partialV D (fun q => Real.log (γ q)) p - c ^ 2 / |p.2|) =
      partialV D (fun q => Real.log (γe q) -
        (ε * (2 - ε) * Real.log 2 + (1 - ε) ^ 2 * Real.log (γ q))) p -
        ε * (2 - ε) * (partialV D (fun q => Real.log (γ q)) p - c ^ 2 / |p.2|) := by
  intro γ γe
  apply o2J2_bracket
  exact o2J2_logDifference ε (hSol.2.1 p hp)
    (o2RiL1_logLapse_differentiable hSol hp hvr)
    (o2RiL1_logLapse_differentiable hSole hp hvre)

/-- Graph node O2-RI-L1, source-system helper (RR-O2 §3.4, D-ell): the
exact quotient/scalar split follows from the two Raychaudhuri equations using
the landed `pDvLogGamma_fst` and frozen within-domain derivatives. -/
theorem o2RiL1_split_of_solutions
    {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ Ω2e re φe : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hSol : IsDoubleNullSolution 2 Λ D Ω2 r φ)
    (hSole : IsDoubleNullSolution 2 Λ D Ω2e re φe) (hp : p ∈ D)
    (hvr : partialV D r p ≠ 0) (hvre : partialV D re p ≠ 0) (ε : ℝ) :
    let γ := Model2.renormLapse D Ω2 r
    let γe := Model2.renormLapse D Ω2e re
    partialV D (fun q => Real.log (γe q) -
        (ε * (2 - ε) * Real.log 2 + (1 - ε) ^ 2 * Real.log (γ q))) p =
      (re p / partialV D re p - r p / partialV D r p) * (partialV D φe p) ^ 2 +
        (r p / partialV D r p) * (partialV D φe p - (1 - ε) * partialV D φ p) *
          (partialV D φe p + (1 - ε) * partialV D φ p) := by
  intro γ γe
  rw [o2J2_logDifference ε (hSol.2.1 p hp)
    (o2RiL1_logLapse_differentiable hSol hp hvr)
    (o2RiL1_logLapse_differentiable hSole hp hvre)]
  rw [Ident.pDvLogGamma_fst hSole hp hvre, Ident.pDvLogGamma_fst hSol hp hvr]
  have h := o2RiL1_quotientSplit
    (re p / partialV D re p) (r p / partialV D r p) (partialV D φe p) (partialV D φ p) ε
  convert h using 1 <;> ring

end CriticalCollapse.O2Chain
