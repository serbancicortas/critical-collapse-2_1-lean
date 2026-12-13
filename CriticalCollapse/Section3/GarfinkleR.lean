module

public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace CriticalCollapse

/-- The area radius of the Garfinkle approximation, `r_Gar(u, v) = (v - u) / 2` (paper L.997–998,
`r0 formula`). -/
noncomputable def garfinkleR (p : ℝ × ℝ) : ℝ :=
  (p.2 - p.1) / 2

end CriticalCollapse
