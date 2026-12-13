module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace CriticalCollapse

/-- The approximate outgoing derivative of the area radius `(∂_v r)_a` of the region near the cone
(paper L.1404–1406, `formula for dv r a`):
`(∂_v r)_a(u, v) = 1/2 + (1/2) 4^{-2c² - 1/2} (|Λ|/(c² + 2)) |v|^{-c²} |u|^{c²+2}`, with real
powers. -/
noncomputable def dvRA (c Λ : ℝ) (p : ℝ × ℝ) : ℝ :=
  1 / 2 + 1 / 2 * (4 : ℝ) ^ (-2 * c ^ 2 - 1 / 2) * (|Λ| / (c ^ 2 + 2)) * |p.2| ^ (-c ^ 2) *
    |p.1| ^ (c ^ 2 + 2)

end CriticalCollapse
