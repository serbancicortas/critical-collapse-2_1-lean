module

public import CriticalCollapse.Model.PartialU
public import CriticalCollapse.Model.PartialV

@[expose] public section

namespace CriticalCollapse

/-- The Hawking mass in double-null coordinates, translated by `1` as in the paper:
`m = 4 Ω⁻² ∂_u r ∂_v r - Λ r² + 1`, where `Ω2 = Ω²` is the squared lapse. -/
noncomputable def hawkingMass (Λ : ℝ) (D : Set (ℝ × ℝ)) (Ω2 r : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  4 * (Ω2 p)⁻¹ * partialU D r p * partialV D r p - Λ * r p ^ 2 + 1

end CriticalCollapse
