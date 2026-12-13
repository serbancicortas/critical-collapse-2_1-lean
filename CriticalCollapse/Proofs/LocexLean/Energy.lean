module

public import CriticalCollapse.Proofs.DoubleNull.GT02
public import CriticalCollapse.Proofs.Ext.Gronwall
public import CriticalCollapse.Proofs.GT03.ConstraintPropagation

@[expose] public section

namespace CriticalCollapse.LocexLean

open Set MeasureTheory
open scoped ENNReal

/-- Sideways trapezoid in (ρ,t) coordinates,. -/
def energyTrapezoid (u v : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ u + p.1 ≤ p.2 ∧ p.2 ≤ v - p.1}

/-- Energy density P in; partialU is the first (ρ) coordinate
and partialV the second (t) coordinate, using frozen within-domain derivatives. -/
noncomputable def energyDensity (D : Set (ℝ × ℝ)) (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialU D φ p ^ 2 + partialV D φ p ^ 2

/-- Time flux Q in, in (ρ,t) coordinates. -/
noncomputable def energyTimeFlux (D : Set (ℝ × ℝ)) (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -2 * (partialV D φ p * partialU D φ p)

/-- Extended nonnegative slice energy from and L.88–90. -/
noncomputable def sliceEnergy (D : Set (ℝ × ℝ)) (φ : ℝ × ℝ → ℝ)
    (u v ρ : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Icc (u + ρ) (v - ρ), ENNReal.ofReal (energyDensity D φ (ρ,t))

/-- Graph node LOCEX-E: the exact scalar multiplier
identity in (ρ,t) coordinates. The geometric hypotheses are local calculus inputs. -/
theorem locexE_multiplier {D : Set (ℝ × ℝ)} {r φ : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hφ : ContDiffOn ℝ 2 φ D)
    {p : ℝ × ℝ} (hp : p ∈ D) (hpi : p ∈ closure (interior D))
    (heq : partialU D (partialU D φ) p - partialV D (partialV D φ) p +
      partialU D r p / r p * partialU D φ p = partialV D r p / r p * partialV D φ p) :
    partialU D (energyDensity D φ) p + partialV D (energyTimeFlux D φ) p =
      2 * (partialV D r p / r p) * partialV D φ p * partialU D φ p -
        2 * (partialU D r p / r p) * partialU D φ p ^ 2 := by
  have hu := DoubleNull.differentiableWithinAt_partialU hφ hD hp
  have hv := DoubleNull.differentiableWithinAt_partialV hφ hD hp
  have hu2 : DifferentiableWithinAt ℝ (fun q => partialU D φ q ^ 2) D p := hu.pow 2
  have hv2 : DifferentiableWithinAt ℝ (fun q => partialV D φ q ^ 2) D p := hv.pow 2
  have hprod : DifferentiableWithinAt ℝ (fun q => partialV D φ q * partialU D φ q) D p := hv.mul hu
  have hc := DoubleNull.partialU_partialV_comm hφ hD hp hpi
  unfold energyDensity energyTimeFlux
  rw [DoubleNull.partialU_add (hD p hp) hu2 hv2,
    DoubleNull.partialU_sq (hD p hp) hu, DoubleNull.partialU_sq (hD p hp) hv,
    GT03.partialV_const_mul (-2) (hD p hp) hprod,
    DoubleNull.partialV_mul (hD p hp) hv hu, ← hc]
  linear_combination 2 * partialU D φ p * heq

/-- Graph node LOCEX-E: weighted Young absorption,
with precisely the coefficient r_t²/(r r_ρ). -/
theorem locexE_absorption {r rρ rt φρ φt : ℝ} (hr : 0 < r) (hρ : 0 < rρ) :
    2 * (rt / r) * φt * φρ ≤ (rρ / r) * φρ ^ 2 + rt ^ 2 / (r * rρ) * φt ^ 2 := by
  apply sub_nonneg.mp
  have he : rρ / r * φρ ^ 2 + rt ^ 2 / (r * rρ) * φt ^ 2 -
      2 * (rt / r) * φt * φρ = (rρ * φρ - rt * φt) ^ 2 / (r * rρ) := by
    field_simp
    ring
  rw [he]
  positivity

/-- Graph node LOCEX-E: the absorbed pointwise
energy inequality before integration on a positive-radius cutoff trapezoid. -/
theorem locexE_pointwise {D : Set (ℝ × ℝ)} {r φ : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hφ : ContDiffOn ℝ 2 φ D)
    {p : ℝ × ℝ} (hp : p ∈ D) (hpi : p ∈ closure (interior D))
    (hr : 0 < r p) (hρ : 0 < partialU D r p)
    (heq : partialU D (partialU D φ) p - partialV D (partialV D φ) p +
      partialU D r p / r p * partialU D φ p = partialV D r p / r p * partialV D φ p) :
    partialU D (energyDensity D φ) p + partialV D (energyTimeFlux D φ) p +
        partialU D r p / r p * partialU D φ p ^ 2 ≤
      partialV D r p ^ 2 / (r p * partialU D r p) * partialV D φ p ^ 2 := by
  have hm := locexE_multiplier hD hφ hp hpi heq
  have ha := locexE_absorption (rt := partialV D r p)
    (φρ := partialU D φ p) (φt := partialV D φ p) hr hρ
  linarith

/-- Graph node LOCEX-E: the two conormal fluxes
are exactly the nonnegative null squares. -/
theorem locexE_nullFluxes (D : Set (ℝ × ℝ)) (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    energyDensity D φ p - energyTimeFlux D φ p =
      (partialV D φ p + partialU D φ p) ^ 2 ∧
    energyDensity D φ p + energyTimeFlux D φ p =
      (partialV D φ p - partialU D φ p) ^ 2 := by
  unfold energyDensity energyTimeFlux
  constructor <;> ring

/-- Graph node LOCEX-E, scalar Gronwall step:
a continuous energy satisfying the derived integral inequality has the precise exponential bound.
The integral inequality is an intermediate input, not an added premise of LOCEX-E. -/
theorem locexE_gronwall_step {E : ℝ → ℝ} {ρ A E₀ : ℝ}
    (hE : ContinuousOn E (Icc 0 ρ)) (hA : 0 ≤ A)
    (h : ∀ s ∈ Icc 0 ρ, E s ≤ E₀ + ∫ t in (0 : ℝ)..s, A * E t) :
    ∀ s ∈ Icc 0 ρ, E s ≤ Real.exp (A * s) * E₀ := by
  simpa [sub_zero, mul_comm] using Ext.gronwall_integral_const hE hA h

end CriticalCollapse.LocexLean
