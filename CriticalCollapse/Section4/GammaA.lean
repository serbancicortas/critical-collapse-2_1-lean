module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import CriticalCollapse.Section3.AlphaC
public import CriticalCollapse.Section4.UCurve

@[expose] public section

namespace CriticalCollapse

/-- The approximate renormalized lapse `γ_a` of the region near the cone (paper L.1373–1375,
`formula for gamma a`), given by
`1/γ_a(u, v) = 4^{2c² - 1/2} (|v|^{c²}/|u|^{c²}) exp((|u_𝒞(v)|^{2-α} - |u|^{2-α})/(2 - α))
  - (|Λ|/4) ∫_{u_𝒞(v)}^u (|u'|^{c²+1}/|u|^{c²}) exp((|u'|^{2-α} - |u|^{2-α})/(2 - α)) du'`,
where `α = alphaC c`, `u_𝒞 = uCurve c Λ`, and the powers are real powers. -/
noncomputable def gammaA (c Λ : ℝ) (p : ℝ × ℝ) : ℝ :=
  ((4 : ℝ) ^ (2 * c ^ 2 - 1 / 2) * (|p.2| ^ (c ^ 2) / |p.1| ^ (c ^ 2)) *
      Real.exp ((|uCurve c Λ p.2| ^ (2 - alphaC c) - |p.1| ^ (2 - alphaC c)) / (2 - alphaC c)) -
    |Λ| / 4 *
      (∫ u' in uCurve c Λ p.2..p.1, |u'| ^ (c ^ 2 + 1) / |p.1| ^ (c ^ 2) *
        Real.exp ((|u'| ^ (2 - alphaC c) - |p.1| ^ (2 - alphaC c)) / (2 - alphaC c))))⁻¹

end CriticalCollapse
