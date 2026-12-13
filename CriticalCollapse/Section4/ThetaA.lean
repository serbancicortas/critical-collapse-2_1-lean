module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import CriticalCollapse.Section4.UCurve
public import CriticalCollapse.Section4.GammaA

@[expose] public section

namespace CriticalCollapse

/-- The approximate renormalized outgoing derivative of the scalar field `θ_a` of the region near
the cone (paper L.1427–1429, `def of theta a`):
`θ_a(u, v) = θ(u_𝒞(v), v) exp ∫_{u_𝒞(v)}^u (|Λ|/4) |u'| γ_a(u', v) du'`, where the trace
`v ↦ θ(u_𝒞(v), v)` of `θ = √r ∂_v φ / ∂_v r` on the matching curve `𝒞` is the argument `θC`, and
`u_𝒞 = uCurve c Λ`, `γ_a = gammaA c Λ`. -/
noncomputable def thetaA (c Λ : ℝ) (θC : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  θC p.2 * Real.exp (∫ u' in uCurve c Λ p.2..p.1, |Λ| / 4 * |u'| * gammaA c Λ (u', p.2))

end CriticalCollapse
