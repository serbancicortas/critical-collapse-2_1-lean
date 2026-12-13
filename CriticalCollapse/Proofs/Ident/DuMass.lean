module

public import CriticalCollapse.Model.IsDoubleNullSolution
public import CriticalCollapse.Model.HawkingMass
public import CriticalCollapse.Proofs.DoubleNull.Calculus
public import CriticalCollapse.Proofs.Ident.Algebraic

@[expose] public section

namespace CriticalCollapse
namespace Ident

/-- Graph node GT-01: the `∂_u` Hawking mass identity. -/
theorem gt01_hawkingMass_du {k : ℕ} {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution k Λ D Ω2 r φ)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    partialU D (fun q => hawkingMass Λ D Ω2 r q) p =
      -4 * (Ω2 p)⁻¹ * partialV D r p * r p * (partialU D φ p) ^ 2 := by
  rcases hsol with ⟨hk, hD, hΩ, hr, hφ, hpos, heq⟩
  have hr2 : ContDiffOn ℝ 2 r D := hr.of_le (by norm_cast; omega)
  have hΩ1 : ContDiffOn ℝ 1 Ω2 D := hΩ.of_le (by norm_cast; omega)
  have hΩinv : ContDiffOn ℝ 1 (fun q => (Ω2 q)⁻¹) D :=
    (hΩ1.inv (fun q hq => (hpos q hq).ne')).of_le (by norm_num)
  have huR : DifferentiableWithinAt ℝ (partialU D r) D p :=
    DoubleNull.differentiableWithinAt_partialU hr2 hD hp
  have hvR : DifferentiableWithinAt ℝ (partialV D r) D p :=
    DoubleNull.differentiableWithinAt_partialV hr2 hD hp
  have hinv : DifferentiableWithinAt ℝ (fun q => (Ω2 q)⁻¹) D p :=
    (hΩinv.differentiableOn (by norm_num)) p hp
  have hprod : DifferentiableWithinAt ℝ
      (fun q => (Ω2 q)⁻¹ * partialU D r q) D p := hinv.mul huR
  have hF : DifferentiableWithinAt ℝ
      (fun q => (Ω2 q)⁻¹ * partialU D r q * partialV D r q) D p := hprod.mul hvR
  have hrDiff : DifferentiableWithinAt ℝ r D p :=
    (hr2.differentiableOn (by norm_num)) p hp
  have hrSq : DifferentiableWithinAt ℝ (fun q => r q ^ 2) D p := hrDiff.pow 2
  have hFderiv := DoubleNull.partialU_mul (hD p hp) hprod hvR
  have hrSqDeriv := DoubleNull.partialU_sq (hD p hp) hrDiff
  have hconstF := DoubleNull.partialU_mul (hD p hp)
    (differentiableWithinAt_const (c := (4 : ℝ))) hF
  have hconstR := DoubleNull.partialU_mul (hD p hp)
    (differentiableWithinAt_const (c := (-Λ : ℝ))) hrSq
  have hconst1 : partialU D (fun _ : ℝ × ℝ => (1 : ℝ)) p = 0 := by
    simp [partialU]
  have hconst4 : partialU D (fun _ : ℝ × ℝ => (4 : ℝ)) p = 0 := by
    simp [partialU]
  have hconstΛ : partialU D (fun _ : ℝ × ℝ => -Λ) p = 0 := by
    simp [partialU]
  have hmassForm : (fun q => hawkingMass Λ D Ω2 r q) =
      (fun q => 4 * ((Ω2 q)⁻¹ * partialU D r q * partialV D r q) +
        (-Λ) * r q ^ 2 + 1) := by
    funext q
    simp [hawkingMass]
    ring
  have hAB : DifferentiableWithinAt ℝ
      (fun q => 4 * ((Ω2 q)⁻¹ * partialU D r q * partialV D r q) +
        (-Λ) * r q ^ 2) D p :=
    (DifferentiableWithinAt.const_mul hF (4 : ℝ)).add
      (DifferentiableWithinAt.const_mul hrSq (-Λ : ℝ))
  have hone : DifferentiableWithinAt ℝ (fun _ : ℝ × ℝ => (1 : ℝ)) D p :=
    differentiableWithinAt_const (c := (1 : ℝ))
  rw [hmassForm, DoubleNull.partialU_add (hD p hp) hAB hone,
    DoubleNull.partialU_add (hD p hp)
      (DifferentiableWithinAt.const_mul hF (4 : ℝ))
      (DifferentiableWithinAt.const_mul hrSq (-Λ : ℝ)),
    hconstF, hconstR, hconst1, hFderiv, hrSqDeriv]
  simp only [add_zero]
  rcases heq p hp with ⟨_, hwaveR, _, hrayU, _⟩
  have hwaveR' : partialU D (partialV D r) p = Λ * Ω2 p * r p / 2 := by
    linarith
  rw [hrayU, hwaveR']
  rw [hconst4, hconstΛ]
  field_simp [ne_of_gt (hpos p hp)]
  ring

end Ident
end CriticalCollapse
