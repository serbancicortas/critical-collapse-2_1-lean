module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

namespace CriticalCollapse

/-- The renormalized lapse `γ_Gar = Ω²_Gar / ∂_v r_Gar` of the Garfinkle approximation with
parameter `c` (paper L.1017–1018, `gamma0 formula`):
`γ_Gar(u, v) = 2 ((1 + √(v/u))² / (4 √(v/u)))^{2c²}`, a real power. -/
noncomputable def garfinkleGamma (c : ℝ) (p : ℝ × ℝ) : ℝ :=
  2 * ((1 + Real.sqrt (p.2 / p.1)) ^ 2 / (4 * Real.sqrt (p.2 / p.1))) ^ (2 * c ^ 2)

end CriticalCollapse
