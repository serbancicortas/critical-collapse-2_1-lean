module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace CriticalCollapse

/-- The constant `κ_{Λ,n} = n 4^{-2c²} |Λ| (c² + 2)⁻¹` of `wave eq for psi II` (paper L.1488), a
real power of `4`. -/
noncomputable def kappaLN (n : ℕ) (c Λ : ℝ) : ℝ :=
  n * (4 : ℝ) ^ (-2 * c ^ 2) * |Λ| * (c ^ 2 + 2)⁻¹

end CriticalCollapse
