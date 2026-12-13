module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import CriticalCollapse.Section3.AlphaC
public import CriticalCollapse.Section3.ZC

@[expose] public section

namespace CriticalCollapse

/-- The matching curve `𝒞 = ℛ^I ∩ ℛ^II` (paper L.1224–1226, `definition of C`):
`𝒞 = {(u, v) : u_in ≤ u < 0, v = -4^z |Λ|^{1/c²} |u|^{1 + α/c²}}`, where `α = alphaC c`,
`z = zC c`, and the powers are real powers. -/
noncomputable def curveC (c Λ uIn : ℝ) : Set (ℝ × ℝ) :=
  {p | uIn ≤ p.1 ∧ p.1 < 0 ∧
    p.2 = -((4 : ℝ) ^ zC c * |Λ| ^ (1 / c ^ 2) * |p.1| ^ (1 + alphaC c / c ^ 2))}

end CriticalCollapse
