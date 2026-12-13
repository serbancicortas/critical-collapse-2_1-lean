module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace CriticalCollapse

/-- The centre data `φ_Γ(u) = -c log(-u)` of Proposition 3.1 (paper L.914–916,
`data phi at center`) and of the Garfinkle approximation (L.989–990, `ansatz phi 0 at center`). -/
noncomputable def phiCenterLog (c : ℝ) : ℝ → ℝ :=
  fun u => -c * Real.log (-u)

end CriticalCollapse
