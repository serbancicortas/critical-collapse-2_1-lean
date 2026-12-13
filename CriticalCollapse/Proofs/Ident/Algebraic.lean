module

public import CriticalCollapse.Model.HawkingMass

@[expose] public section

namespace CriticalCollapse
namespace Ident

/-- Graph node GT-01: the algebraic Hawking mass identity in the frozen carrier. -/
theorem gt01_hawkingMass_identity {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hΛ : Λ ≤ 0) :
    hawkingMass Λ D Ω2 r p - 1 - |Λ| * r p ^ 2 =
      4 * (Ω2 p)⁻¹ * partialU D r p * partialV D r p := by
  unfold hawkingMass
  rw [abs_of_nonpos hΛ]
  ring

end Ident
end CriticalCollapse
