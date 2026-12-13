module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import CriticalCollapse.Section3.AlphaC
public import CriticalCollapse.Section3.ZC

@[expose] public section

namespace CriticalCollapse

/-- The parametrization `u_𝒞(v) = -4^{-c² z/(c² + α)} |Λ|^{-1/(c² + α)} |v|^{c²/(c² + α)}` of the
matching curve `𝒞` by `v` (paper L.1302–1303), where `α = alphaC c`, `z = zC c`, and the powers
are real powers. -/
noncomputable def uCurve (c Λ v : ℝ) : ℝ :=
  -((4 : ℝ) ^ (-(c ^ 2 * zC c) / (c ^ 2 + alphaC c)) * |Λ| ^ (-1 / (c ^ 2 + alphaC c)) *
    |v| ^ (c ^ 2 / (c ^ 2 + alphaC c)))

end CriticalCollapse
