module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import CriticalCollapse.Section3.AlphaC
public import CriticalCollapse.Section3.ZC

@[expose] public section

namespace CriticalCollapse

/-- The parametrization `v_𝒞(u) = -4^z |Λ|^{1/c²} |u|^{1 + α/c²}` of the matching curve `𝒞` by
`u` (paper L.1301), where `α = alphaC c`, `z = zC c`, and the powers are real powers. -/
noncomputable def vCurve (c Λ u : ℝ) : ℝ :=
  -((4 : ℝ) ^ zC c * |Λ| ^ (1 / c ^ 2) * |u| ^ (1 + alphaC c / c ^ 2))

end CriticalCollapse
