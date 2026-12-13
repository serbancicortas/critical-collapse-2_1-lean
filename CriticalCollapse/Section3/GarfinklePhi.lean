module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

namespace CriticalCollapse

/-- The scalar field of the Garfinkle approximation with parameter `c` (paper L.1012–1013,
`phi0 formula`): `φ_Gar(u, v) = -c log(-u) - 2c log(½ (1 + √(v/u)))`. -/
noncomputable def garfinklePhi (c : ℝ) (p : ℝ × ℝ) : ℝ :=
  -c * Real.log (-p.1) - 2 * c * Real.log (1 / 2 * (1 + Real.sqrt (p.2 / p.1)))

end CriticalCollapse
