module

public import CriticalCollapse.Proofs.LocexW168.RadiusFactor

@[expose] public section

namespace CriticalCollapse.LocexW168

open Set Loc4 Loc4b CriticalCollapse.DoubleNull

/-- Auxiliary coordinate derivative identity for the radial factorization. -/
lemma partialU_fst_factor {D : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hD : UniqueDiffWithinAt ℝ D p) :
    partialU D (fun q : ℝ × ℝ => q.1) p = 1 := by
  have h : HasFDerivWithinAt (fun q : ℝ × ℝ => q.1)
      (ContinuousLinearMap.fst ℝ ℝ ℝ) D p :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.hasFDerivWithinAt
  rw [partialU_eq_of_hasFDerivWithinAt h hD]
  simp

/-- Auxiliary temporal coordinate derivative identity for the radial factorization. -/
lemma partialV_fst_factor {D : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hD : UniqueDiffWithinAt ℝ D p) :
    partialV D (fun q : ℝ × ℝ => q.1) p = 0 := by
  have h : HasFDerivWithinAt (fun q : ℝ × ℝ => q.1)
      (ContinuousLinearMap.fst ℝ ℝ ℝ) D p :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.hasFDerivWithinAt
  rw [partialV_eq_of_hasFDerivWithinAt h hD]
  simp

/-- (W-b): once the source positivity
`R>0` is supplied, the factorization `r=ρR` gives the two exact coefficient
identities on the punctured closed triangle. The positivity premise is discharged
for proposition-class solutions by LOCEX-POS. -/
theorem locexW_radiusFactorCoefficients {t₀ δ : ℝ} (hδ : 0 < δ)
    {r R : ℝ × ℝ → ℝ}
    (hR : ContDiffOn ℝ 1 R (deltaJ t₀ δ))
    (hfactor : ∀ p ∈ deltaJ t₀ δ, r p = p.1 * R p)
    (hRpos : ∀ p ∈ deltaJ t₀ δ, 0 < R p)
    {p : ℝ × ℝ} (hp : p ∈ deltaJ t₀ δ) (hρ : 0 < p.1) :
    partialU (deltaJ t₀ δ) r p / r p =
        1 / p.1 + partialU (deltaJ t₀ δ) R p / R p ∧
      partialV (deltaJ t₀ δ) r p / r p =
        partialV (deltaJ t₀ δ) R p / R p := by
  let D := deltaJ t₀ δ
  have hD : UniqueDiffWithinAt ℝ D p := uniqueDiffOn_deltaJ t₀ hδ p hp
  have hRdiff : DifferentiableWithinAt ℝ R D p :=
    DoubleNull.differentiableWithinAt_of_contDiffOn hR (by norm_num) hp
  have hfirst : DifferentiableWithinAt ℝ (fun q : ℝ × ℝ => q.1) D p :=
    differentiableWithinAt_fst
  have hEq : EqOn r (fun q : ℝ × ℝ => q.1 * R q) D := hfactor
  have hU : partialU D r p = R p + p.1 * partialU D R p := by
    rw [DoubleNull.partialU_congr hEq hp, partialU_mul hD hfirst hRdiff,
      partialU_fst_factor hD]
    ring
  have hV : partialV D r p = p.1 * partialV D R p := by
    rw [DoubleNull.partialV_congr hEq hp, partialV_mul hD hfirst hRdiff,
      partialV_fst_factor hD]
    ring
  have hRp : R p ≠ 0 := (hRpos p hp).ne'
  have hrp : r p ≠ 0 := by rw [hfactor p hp]; exact (mul_ne_zero hρ.ne' hRp)
  constructor
  · rw [hU, hfactor p hp]
    field_simp
    ring
  · rw [hV, hfactor p hp]
    field_simp
    ring

end CriticalCollapse.LocexW168
