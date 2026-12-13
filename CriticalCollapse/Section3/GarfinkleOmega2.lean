module

public import CriticalCollapse.Model.PartialV
public import CriticalCollapse.Section3.GarfinkleDomain
public import CriticalCollapse.Section3.GarfinkleR
public import CriticalCollapse.Section3.GarfinkleGamma

@[expose] public section

namespace CriticalCollapse

/-- The squared lapse `Ω²_Gar` of the Garfinkle approximation with parameter `c`, read off from
`gamma0 formula` (paper L.1017–1018), `γ_Gar = Ω²_Gar / ∂_v r_Gar`, as
`Ω²_Gar = γ_Gar ∂_v r_Gar`, with `∂_v r_Gar` taken within `D₀`. -/
noncomputable def garfinkleOmega2 (c : ℝ) (p : ℝ × ℝ) : ℝ :=
  garfinkleGamma c p * partialV garfinkleDomain garfinkleR p

end CriticalCollapse
