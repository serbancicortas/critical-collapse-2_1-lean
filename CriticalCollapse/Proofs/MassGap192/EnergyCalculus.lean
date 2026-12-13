module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section

namespace CriticalCollapse.MassGap192

open Set intervalIntegral

/--: the regular mass-gap region
`D_{rho_0} = D ∩ {v ≤ 2 rho_0}`. -/
def massGapRegion (D : Set (ℝ × ℝ)) (rho₀ : ℝ) : Set (ℝ × ℝ) :=
  D ∩ {p | p.2 ≤ 2 * rho₀}

/--: the radial Abel average
`avg_r f = (2 sqrt(r))⁻¹ ∫₀ʳ f(s) s⁻¹ᐟ² ds`, used for positive radius. -/
noncomputable def radialAverage (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  (2 * Real.sqrt r)⁻¹ * ∫ s in (0 : ℝ)..r, f s * (Real.sqrt s)⁻¹

/--: the data-cone restriction of
`Psi = r^(3/2) d_r w`; the derivative is within the closed data interval. -/
noncomputable def dataConePsi (R : ℝ) (w : ℝ → ℝ) (r : ℝ) : ℝ :=
  r ^ (3 / 2 : ℝ) * derivWithin w (Icc 0 R) r

/--: the Bondi mass identities (B5) and (B6), together with
the MG-REG mass gap, imply the radial mass derivative lower bound used in the
energy integration. -/
theorem mgH1Energy_bondiDerivativeLowerBound
    {Λ δ rad m gamBar gam x mdot : ℝ}
    (hrad : 0 ≤ rad)
    (hgap : m ≤ 1 - δ)
    (hB6 : m = 1 - 2 * gamBar / gam + |Λ| * rad ^ 2)
    (hB5 : mdot = 2 * rad * (gamBar / gam) * x ^ 2) :
    δ * rad * x ^ 2 ≤ mdot := by
  have hratio : 2 * (gamBar / gam) = 1 - m + |Λ| * rad ^ 2 := by
    rw [hB6]
    ring
  rw [hB5]
  have hradx : 0 ≤ rad * x ^ 2 := mul_nonneg hrad (sq_nonneg x)
  have hlam : 0 ≤ |Λ| * rad ^ 2 := mul_nonneg (abs_nonneg Λ) (sq_nonneg rad)
  have hcoef : δ ≤ 1 - m + |Λ| * rad ^ 2 := by linarith
  have hmul := mul_le_mul_of_nonneg_right hcoef hradx
  calc
    δ * rad * x ^ 2 = δ * (rad * x ^ 2) := by ring
    _ ≤ (1 - m + |Λ| * rad ^ 2) * (rad * x ^ 2) := hmul
    _ = 2 * rad * (gamBar / gam) * x ^ 2 := by rw [← hratio]; ring

/-- (the integration step in MG-H1-ENERGY): if a radial mass
has derivative at least `δ s X(s)^2`, vanishes at the centre, and is at most
one at radius `r`, then the weighted scalar energy is at most `1/δ`. -/
theorem mgH1Energy_integral_of_derivative_lower_bound
    {r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 < δ)
    {m X g : ℝ → ℝ}
    (hX : ContinuousOn X (Icc 0 r)) (hg : ContinuousOn g (Icc 0 r))
    (hm0 : m 0 = 0)
    (hderiv : ∀ s ∈ Icc 0 r, HasDerivAt m (g s) s)
    (hlower : ∀ s ∈ Icc 0 r, δ * s * X s ^ 2 ≤ g s)
    (hmr : m r ≤ 1) :
    (∫ s in (0 : ℝ)..r, s * X s ^ 2 ≤ m r / δ) ∧ m r / δ ≤ 1 / δ := by
  have hcont : ContinuousOn (fun s => δ * s * X s ^ 2) (Icc 0 r) := by
    fun_prop
  have hmono : (∫ s in (0 : ℝ)..r, δ * s * X s ^ 2) ≤
      ∫ s in (0 : ℝ)..r, g s := by
    apply intervalIntegral.integral_mono_on hr
    · exact hcont.intervalIntegrable_of_Icc hr
    · exact hg.intervalIntegrable_of_Icc hr
    · intro s hs
      exact hlower s hs
  have hftc : (∫ s in (0 : ℝ)..r, g s) = m r := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => hderiv s (by rw [uIcc_of_le hr] at hs; exact hs))
      (hg.intervalIntegrable_of_Icc hr)]
    simp [hm0]
  have hδint : δ * (∫ s in (0 : ℝ)..r, s * X s ^ 2) ≤ m r := by
    calc
      δ * (∫ s in (0 : ℝ)..r, s * X s ^ 2) =
          ∫ s in (0 : ℝ)..r, δ * (s * X s ^ 2) := by rw [integral_const_mul]
      _ ≤ ∫ s in (0 : ℝ)..r, g s := by simpa [mul_assoc] using hmono
      _ = m r := hftc
  have henergy : ∫ s in (0 : ℝ)..r, s * X s ^ 2 ≤ m r / δ := by
    exact (le_div_iff₀ hδ).2 (by nlinarith)
  exact ⟨henergy, div_le_div_of_nonneg_right hmr hδ.le⟩

/--: source-form radial Bondi identities (B5), (B6),
the MG-REG mass gap, and the centre value imply the H1 energy estimate on a
radial interval. This calculus export leaves the geometric chart restriction
to its caller. -/
theorem mgH1Energy_fromBondiRadialData
    {r δ Λ : ℝ} (hr : 0 ≤ r) (hδ : 0 < δ)
    {m X gamBar gam : ℝ → ℝ}
    (hX : ContinuousOn X (Icc 0 r))
    (hgamBar : ContinuousOn gamBar (Icc 0 r))
    (hgam : ContinuousOn gam (Icc 0 r))
    (hgamPos : ∀ s ∈ Icc 0 r, 0 < gam s)
    (hm0 : m 0 = 0)
    (hB5 : ∀ s ∈ Icc 0 r,
      HasDerivAt m (2 * s * (gamBar s / gam s) * X s ^ 2) s)
    (hB6 : ∀ s ∈ Icc 0 r,
      m s = 1 - 2 * gamBar s / gam s + |Λ| * s ^ 2)
    (hgap : ∀ s ∈ Icc 0 r, m s ≤ 1 - δ)
    (hmr : m r ≤ 1) :
    ∫ s in (0 : ℝ)..r, s * X s ^ 2 ≤ m r / δ ∧
      m r / δ ≤ 1 / δ := by
  let g : ℝ → ℝ := fun s => 2 * s * (gamBar s / gam s) * X s ^ 2
  have hg : ContinuousOn g (Icc 0 r) := by
    have hc : ContinuousOn (fun s => gamBar s / gam s) (Icc 0 r) :=
      hgamBar.div hgam (fun s hs => (hgamPos s hs).ne')
    change ContinuousOn (fun s => 2 * s * (gamBar s / gam s) * X s ^ 2) (Icc 0 r)
    fun_prop
  have hlow : ∀ s ∈ Icc 0 r, δ * s * X s ^ 2 ≤ g s := by
    intro s hs
    have h := mgH1Energy_bondiDerivativeLowerBound (Λ := Λ) (δ := δ)
      (rad := s) (m := m s) (gamBar := gamBar s) (gam := gam s) (x := X s)
      (mdot := 2 * s * (gamBar s / gam s) * X s ^ 2) hs.1
      (hgap s hs) (hB6 s hs) rfl
    dsimp [g]
    simpa [mul_assoc] using h
  have henergy := mgH1Energy_integral_of_derivative_lower_bound hr hδ hX hg hm0
    (by intro s hs; simpa [g] using hB5 s hs) hlow hmr
  exact henergy

end CriticalCollapse.MassGap192
