module

public import CriticalCollapse.Proofs.Mgh1o297.CutoffIdentity

@[expose] public section
namespace CriticalCollapse.MgEndB
open Set MeasureTheory Mg155 Cont180 Mgp282 Mgh1o297

/--: the weighted radial slice energy of
`Ψ = r^(3/2) ∂r w`, from cutoff ε to the outer generator at model time t.
All radial derivatives are within the full Bondi image. -/
noncomputable def psiSlice (D : Set (ℝ × ℝ)) (r φ : ℝ × ℝ → ℝ)
    (a σ ε t : ℝ) : ℝ :=
  let U := bondiImage D r a
  let ps := psi U (bondiW D r φ a)
  ∫ y in ε..r (t,a), y ^ (-σ) * partialV U ps (uB D r t,y) ^ 2

/--: the source bulk density of the weighted Ψ energy.
This is an integrand, rather than a bundled estimate. -/
noncomputable def psiBulkDensity (D : Set (ℝ × ℝ)) (r φ : ℝ × ℝ → ℝ)
    (a σ : ℝ) (q : ℝ × ℝ) : ℝ :=
  let U := bondiImage D r a
  let ps := psi U (bondiW D r φ a)
  partialV U ps q ^ 2 / q.2 ^ (1 + σ) + ps q ^ 2 / q.2 ^ (3 + σ)

/--: the uncut source bulk on the compact
time truncation, integrated with the actual Bondi area measure du dr. -/
noncomputable def psiBulk (D : Set (ℝ × ℝ)) (r φ : ℝ × ℝ → ℝ)
    (a σ t : ℝ) : ℝ :=
  ∫ q in truncBondi D r a t, psiBulkDensity D r φ a σ q

/--: the cutoff source bulk on `D^ε`, with the
same actual Bondi integrand as the uncut energy. -/
noncomputable def psiCutoffBulk (D : Set (ℝ × ℝ)) (r φ : ℝ × ℝ → ℝ)
    (a σ ε t : ℝ) : ℝ :=
  ∫ q in cutoffBondi D r a t ε, psiBulkDensity D r φ a σ q

/--: the bulk density is nonnegative at every
nonnegative radius, including the centre convention for real powers. -/
theorem psiBulkDensity_nonneg (D : Set (ℝ × ℝ)) (r φ : ℝ × ℝ → ℝ)
    (a σ : ℝ) {q : ℝ × ℝ} (hq : 0 ≤ q.2) :
    0 ≤ psiBulkDensity D r φ a σ q := by
  unfold psiBulkDensity
  positivity

end CriticalCollapse.MgEndB
