module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import CriticalCollapse.Section3.AlphaC
public import CriticalCollapse.Section3.ZC

@[expose] public section

namespace CriticalCollapse

/-- The region near the cone `ℛ^II` of Proposition 4.1 (paper L.1220–1222, `definition of RII`),
in the centre-normalized double-null gauge `(u, v)` of Proposition 3.1:
`ℛ^II = {(u, v) : u_in ≤ u < 0, -4^z |Λ|^{1/c²} |u|^{1 + α/c²} ≤ v < 0}`, where `α = alphaC c`,
`z = zC c`, and the powers are real powers. -/
noncomputable def regionII (c Λ uIn : ℝ) : Set (ℝ × ℝ) :=
  {p | uIn ≤ p.1 ∧ p.1 < 0 ∧
    -((4 : ℝ) ^ zC c * |Λ| ^ (1 / c ^ 2) * |p.1| ^ (1 + alphaC c / c ^ 2)) ≤ p.2 ∧ p.2 < 0}

end CriticalCollapse
