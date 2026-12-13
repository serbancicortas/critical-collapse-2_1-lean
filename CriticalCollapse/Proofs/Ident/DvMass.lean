module

public import CriticalCollapse.Model.IsDoubleNullSolution
public import CriticalCollapse.Model.HawkingMass
public import CriticalCollapse.Proofs.DoubleNull.Calculus
public import CriticalCollapse.Proofs.Ident.Algebraic
public import CriticalCollapse.Proofs.Ident.DuMass

@[expose] public section

namespace CriticalCollapse
namespace Ident

/-- Graph node GT-01: the `∂_v` Hawking mass identity. -/
theorem gt01_hawkingMass_dv {k : ℕ} {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution k Λ D Ω2 r φ)
    {p : ℝ × ℝ} (hp : p ∈ D) (hpi : p ∈ closure (interior D)) :
    partialV D (fun q => hawkingMass Λ D Ω2 r q) p =
      -4 * (Ω2 p)⁻¹ * partialU D r p * r p * (partialV D φ p) ^ 2 := by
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
      (fun q => (Ω2 q)⁻¹ * partialV D r q) D p := hinv.mul hvR
  have hrDiff : DifferentiableWithinAt ℝ r D p :=
    (hr2.differentiableOn (by norm_num)) p hp
  have hrSq : DifferentiableWithinAt ℝ (fun q => r q ^ 2) D p := hrDiff.pow 2
  have hterm : DifferentiableWithinAt ℝ
      (fun q => partialU D r q * ((Ω2 q)⁻¹ * partialV D r q)) D p := huR.mul hprod
  have htermDeriv := DoubleNull.partialV_mul (hD p hp) huR hprod
  have hrSqDeriv := DoubleNull.partialV_sq (hD p hp) hrDiff
  have hconst4 : partialV D (fun _ : ℝ × ℝ => (4 : ℝ)) p = 0 := by simp [partialV]
  have hconstΛ : partialV D (fun _ : ℝ × ℝ => -Λ) p = 0 := by simp [partialV]
  have hconst1 : partialV D (fun _ : ℝ × ℝ => (1 : ℝ)) p = 0 := by simp [partialV]
  have hΛsqDeriv := DoubleNull.partialV_mul (hD p hp)
    (differentiableWithinAt_const (c := (-Λ : ℝ))) hrSq
  rw [hconstΛ, hrSqDeriv] at hΛsqDeriv
  have hmassForm : (fun q => hawkingMass Λ D Ω2 r q) =
      (fun q => 4 * (partialU D r q * ((Ω2 q)⁻¹ * partialV D r q)) +
        (-Λ) * r q ^ 2 + 1) := by
    funext q
    simp [hawkingMass]
    ring
  have hAB : DifferentiableWithinAt ℝ
      (fun q => 4 * (partialU D r q * ((Ω2 q)⁻¹ * partialV D r q)) +
        (-Λ) * r q ^ 2) D p :=
    (DifferentiableWithinAt.const_mul hterm (4 : ℝ)).add
      (DifferentiableWithinAt.const_mul hrSq (-Λ : ℝ))
  have hone : DifferentiableWithinAt ℝ (fun _ : ℝ × ℝ => (1 : ℝ)) D p :=
    differentiableWithinAt_const (c := (1 : ℝ))
  have hABderiv := DoubleNull.partialV_add (hD p hp)
    (DifferentiableWithinAt.const_mul hterm (4 : ℝ))
    (DifferentiableWithinAt.const_mul hrSq (-Λ : ℝ))
  have hsumderiv := DoubleNull.partialV_add (hD p hp) hAB hone
  rw [hmassForm, hsumderiv, hABderiv]
  rw [DoubleNull.partialV_mul (hD p hp)
      (differentiableWithinAt_const (c := (4 : ℝ))) hterm,
    hconst4, htermDeriv, hΛsqDeriv, hconst1]
  simp only [zero_mul, zero_add, add_zero]
  rcases heq p hp with ⟨_, hwaveR, _, _, hrayV⟩
  have hcomm := DoubleNull.partialU_partialV_comm hr2 hD hp hpi
  have hwaveR' : partialV D (partialU D r) p = Λ * Ω2 p * r p / 2 := by
    rw [← hcomm]
    linarith
  rw [hrayV, hwaveR']
  field_simp [ne_of_gt (hpos p hp)]
  ring

end Ident
end CriticalCollapse

