module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs

@[expose] public section

namespace CriticalCollapse
namespace Elem

open Set intervalIntegral

/-- (L.64-70): the data lapse
`Ω_d²(ρ) := exp(∫₀^ρ s φ_d'(s)² ds)`.  Here `R` is the cone length, `φ_d` the data as a
function of area radius on `[0, R]`, and `φ_d'` is the within-domain derivative on `[0, R]`. -/
noncomputable def dataOmega2 (R : ℝ) (φd : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  Real.exp (∫ s in (0 : ℝ)..ρ, s * (derivWithin φd (Icc 0 R) s) ^ 2)

/-- (L.64-70): `γ_d(ρ) := 2 Ω_d²(ρ)`. -/
noncomputable def dataGamma (R : ℝ) (φd : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  2 * dataOmega2 R φd ρ

/-- (L.64-70): the data mass
`𝔪(φ_d, ρ) := 1 + |Λ|ρ² − Ω_d²(ρ)⁻¹ (1 + 2|Λ| ∫₀^ρ Ω_d²(s) s ds)`. -/
noncomputable def dataMass (Λ R : ℝ) (φd : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  1 + |Λ| * ρ ^ 2 -
    (dataOmega2 R φd ρ)⁻¹ * (1 + 2 * |Λ| * ∫ s in (0 : ℝ)..ρ, dataOmega2 R φd s * s)

lemma dataOmega2_pos (R : ℝ) (φd : ℝ → ℝ) (ρ : ℝ) : 0 < dataOmega2 R φd ρ :=
  Real.exp_pos _

/-- MG-DATA-MASSp (mg-data-mass-prime, L199): for `Λ < 0`, `φ_d ∈ C¹` on `[0,R]`
and `ρ ∈ [0,R]`, `𝔪(φ_d, ρ) ≤ 1 + |Λ|ρ² − 2/γ_d(ρ)`. -/
theorem mgDataMassp {Λ R : ℝ} (_hΛ : Λ < 0) {φd : ℝ → ℝ}
    (_hφ : ContDiffOn ℝ 1 φd (Icc 0 R)) {ρ : ℝ} (hρ : ρ ∈ Icc 0 R) :
    dataMass Λ R φd ρ ≤ 1 + |Λ| * ρ ^ 2 - 2 / dataGamma R φd ρ := by
  have hΩ := dataOmega2_pos R φd ρ
  have hI : 0 ≤ ∫ s in (0 : ℝ)..ρ, dataOmega2 R φd s * s :=
    intervalIntegral.integral_nonneg hρ.1 fun s hs =>
      mul_nonneg (dataOmega2_pos R φd s).le hs.1
  have habs : 0 ≤ |Λ| := abs_nonneg Λ
  have h2 : 2 / dataGamma R φd ρ = (dataOmega2 R φd ρ)⁻¹ := by
    unfold dataGamma
    field_simp
  unfold dataMass
  rw [h2]
  have : (dataOmega2 R φd ρ)⁻¹ ≤
      (dataOmega2 R φd ρ)⁻¹ * (1 + 2 * |Λ| * ∫ s in (0 : ℝ)..ρ, dataOmega2 R φd s * s) := by
    have hinv : 0 < (dataOmega2 R φd ρ)⁻¹ := inv_pos.mpr hΩ
    have : 1 ≤ 1 + 2 * |Λ| * ∫ s in (0 : ℝ)..ρ, dataOmega2 R φd s * s := by
      have : 0 ≤ 2 * |Λ| * ∫ s in (0 : ℝ)..ρ, dataOmega2 R φd s * s := by positivity
      linarith
    nlinarith
  linarith

end Elem
end CriticalCollapse
