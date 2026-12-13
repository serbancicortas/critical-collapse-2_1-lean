module

public import CriticalCollapse.Model.IsDoubleNullSolution
public import CriticalCollapse.Proofs.DoubleNull.Calculus
public import CriticalCollapse.Proofs.Calc.PartialCalc

@[expose] public section

namespace CriticalCollapse
namespace Trans

open Set

/-- Graph node H4-TRANS: the wave equation implies the transport identity
for `sqrt r * partialV φ` on any domain with the frozen within-domain partials. -/
theorem h4Trans_transport {D : Set (ℝ × ℝ)} {Λ : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 4 Λ D Ω2 r φ) (hrpos : ∀ p ∈ D, 0 < r p)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    partialU D (fun q => Real.sqrt (r q) * partialV D φ q) p =
      -(partialV D r p * partialU D φ p) / (2 * Real.sqrt (r p)) := by
  rcases hsol with ⟨_, hD, hΩ, hr, hφ, hΩpos, hwave⟩
  have hD' := hD p hp
  have hr1 : ContDiffOn ℝ 1 r D := hr.of_le (by norm_num)
  have hφ2 : ContDiffOn ℝ 2 φ D := hφ.of_le (by norm_num)
  have hrDiff := DoubleNull.differentiableWithinAt_of_contDiffOn hr1 (by norm_num) hp
  have hφV1 : ContDiffOn ℝ 1 (partialV D φ) D :=
    CriticalCollapse.Calc.contDiffOn_partialV hD hφ2
  have hφVDiff := DoubleNull.differentiableWithinAt_partialV hφ2 hD hp
  have hrootDiff : DifferentiableWithinAt ℝ (fun q => Real.sqrt (r q)) D p :=
    hrDiff.sqrt (ne_of_gt (hrpos p hp))
  have hrootD : partialU D (fun q => Real.sqrt (r q)) p =
      partialU D r p / (2 * Real.sqrt (r p)) := by
    rw [DoubleNull.partialU_eq_of_hasFDerivWithinAt
      ((hrDiff.hasFDerivWithinAt.sqrt (ne_of_gt (hrpos p hp)))) hD']
    simp [partialU, smul_eq_mul, mul_comm]
    field_simp [ne_of_gt (Real.sqrt_pos.2 (hrpos p hp))]
  rw [DoubleNull.partialU_mul hD' hrootDiff hφVDiff, hrootD]
  have hw := (hwave p hp).1
  have hs : Real.sqrt (r p) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (hrpos p hp))
  have hsq : Real.sqrt (r p) ^ 2 = r p := Real.sq_sqrt (hrpos p hp).le
  field_simp [hs]
  rw [hsq]
  nlinarith [hw]

end Trans
end CriticalCollapse
