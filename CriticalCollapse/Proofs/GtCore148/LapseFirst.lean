module

public import CriticalCollapse.Proofs.GT03.ConstraintPropagation

@[expose] public section
namespace CriticalCollapse.GtCore148

/-- Graph node GT-22#higher-order-induction:
the positive lapse derivative equals lapse times the corresponding logarithmic
derivative, for the frozen within-domain operators. -/
theorem gt22_lapse_derivatives {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ D Ω r φ) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialU D Ω p = Ω p*partialU D (fun q => Real.log (Ω q)) p ∧
    partialV D Ω p = Ω p*partialV D (fun q => Real.log (Ω q)) p := by
  have hd := hs.2.2.1.differentiableOn (by norm_num) p hp
  have hne := (hs.2.2.2.2.2.1 p hp).ne'
  constructor
  · rw [GT03.partialU_log (hs.2.1 p hp) hd hne,← mul_assoc,mul_inv_cancel₀ hne,one_mul]
  · rw [GT03.partialV_log (hs.2.1 p hp) hd hne,← mul_assoc,mul_inv_cancel₀ hne,one_mul]

end CriticalCollapse.GtCore148
