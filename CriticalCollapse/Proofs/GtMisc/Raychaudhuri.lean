module

public import CriticalCollapse.Proofs.GT03.ConstraintPropagation

@[expose] public section
namespace CriticalCollapse.GtMisc
open Set DoubleNull

/-- Graph node GT-22#first-order-bounds:
the two frozen Raychaudhuri equations solve for the pure second radius jets,
with the logarithmic lapse and all derivatives taken within D. -/
theorem gt22_pureRadius_equations {k : ℕ} {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (h : IsDoubleNullSolution k Λ D Ω2 r φ)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    partialU D (partialU D r) p=partialU D (fun q => Real.log (Ω2 q)) p*partialU D r p-r p*partialU D φ p^2 ∧
    partialV D (partialV D r) p=partialV D (fun q => Real.log (Ω2 q)) p*partialV D r p-r p*partialV D φ p^2 := by
  have hdΩ := h.2.2.1.differentiableOn (by have hk := h.1; norm_cast at hk ⊢; omega) p hp
  have hr2 : ContDiffOn ℝ 2 r D := h.2.2.2.1.of_le (by
    have hk := h.1; norm_cast at hk ⊢; omega)
  have hdU := (contDiffOn_partialU (n := 1) hr2 h.2.1).differentiableOn one_ne_zero p hp
  have hdV := (contDiffOn_partialV (n := 1) hr2 h.2.1).differentiableOn one_ne_zero p hp
  have hΩ := h.2.2.2.2.2.1 p hp
  have hne := hΩ.ne'
  have hinv := (hasFDerivAt_inv' hne).comp_hasFDerivWithinAt p hdΩ.hasFDerivWithinAt
  have hiU : partialU D (fun q => (Ω2 q)⁻¹) p= -(Ω2 p)⁻¹^2*partialU D Ω2 p := by
    have hv := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (1,0)) (hinv.fderivWithin (h.2.1 p hp))
    simpa [partialU,Function.comp_def,pow_two,mul_comm,mul_left_comm,mul_assoc] using hv
  have hiV : partialV D (fun q => (Ω2 q)⁻¹) p= -(Ω2 p)⁻¹^2*partialV D Ω2 p := by
    have hv := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0,1)) (hinv.fderivWithin (h.2.1 p hp))
    simpa [partialV,Function.comp_def,pow_two,mul_comm,mul_left_comm,mul_assoc] using hv
  have hU : partialU D (fun q => (Ω2 q)⁻¹*partialU D r q) p=
      (Ω2 p)⁻¹*partialU D (partialU D r) p-(Ω2 p)⁻¹^2*partialU D Ω2 p*partialU D r p := by
    rw [partialU_mul (f := fun q => (Ω2 q)⁻¹) (g := partialU D r) (h.2.1 p hp) (by simpa only [Function.comp_def] using hinv.differentiableWithinAt) hdU,hiU]
    ring
  have hV : partialV D (fun q => (Ω2 q)⁻¹*partialV D r q) p=
      (Ω2 p)⁻¹*partialV D (partialV D r) p-(Ω2 p)⁻¹^2*partialV D Ω2 p*partialV D r p := by
    rw [partialV_mul (f := fun q => (Ω2 q)⁻¹) (g := partialV D r) (h.2.1 p hp) (by simpa only [Function.comp_def] using hinv.differentiableWithinAt) hdV,hiV]
    ring
  have hRayU := (h.2.2.2.2.2.2 p hp).2.2.2.1
  have hRayV := (h.2.2.2.2.2.2 p hp).2.2.2.2
  rw [hU] at hRayU
  rw [hV] at hRayV
  rw [GT03.partialU_log (h.2.1 p hp) hdΩ hne,GT03.partialV_log (h.2.1 p hp) hdΩ hne]
  constructor
  · field_simp [hne] at hRayU ⊢
    nlinarith only [hRayU]
  · field_simp [hne] at hRayV ⊢
    nlinarith only [hRayV]

end CriticalCollapse.GtMisc
