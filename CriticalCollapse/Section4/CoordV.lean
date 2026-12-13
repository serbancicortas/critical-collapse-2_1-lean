module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace CriticalCollapse

/-- The outgoing null coordinate `V = -|v|^{1/(2n)}` of Proposition 4.1 (paper L.1242, L.1411),
a real power, as a function of the double-null coordinate `v`. -/
noncomputable def coordV (n : ℕ) (v : ℝ) : ℝ :=
  -|v| ^ (1 / (2 * (n : ℝ)))

end CriticalCollapse
