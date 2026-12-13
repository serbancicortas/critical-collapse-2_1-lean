module

public import CriticalCollapse.Proofs.Skel.O2_D2
public import CriticalCollapse.Proofs.Skel.P_region_i_epsilon_proposition_bondi_differences
public import CriticalCollapse.Proofs.Skel.P_region_ii_epsilon_part_1_proposition_c1_difference_double_null
public import CriticalCollapse.Proofs.Skel.P_region_ii_epsilon_part_1_proposition_bondi_dr2_phi_transport
import CriticalCollapse.Proofs.RiiOwnerB.FinalScalarClosedSource
import CriticalCollapse.Proofs.RiiOwnerB.FinalScalarBoundaryLimit

@[expose] public section

namespace CriticalCollapse.Cond

open B0

set_option autoImplicit false

set_option linter.unusedVariables false in
/-- Combine the weighted boundary and source bounds in the audited transport
interface. O2-D2 supplies the loss threshold for `n` uniformly in `Λ`. The interface takes
the boundary and source estimates in transport form on the entire strip, so
the estimate applies at seam points on the same epsilon range. -/
theorem P_region_ii_epsilon_part_1_proposition_bondi_dr2_phi_transport_of_skel
    (h_O2_D2 : Skel.O2_D2)
    (h_P_region_i_epsilon_proposition_bondi_differences :
      Skel.P_region_i_epsilon_proposition_bondi_differences)
    (h_P_region_ii_epsilon_part_1_proposition_c1_difference_double_null :
      Skel.P_region_ii_epsilon_part_1_proposition_c1_difference_double_null) :
    Skel.P_region_ii_epsilon_part_1_proposition_bondi_dr2_phi_transport := by
  intro n hn Λ hΛ c α
  obtain ⟨η₀, hη₀, hη₀max, _⟩ := h_O2_D2 n hn
  refine ⟨η₀, hη₀, hη₀max, ?_⟩
  intro η _ θ C₁ _ CRI _ CD₂ hCD₂
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let E : ℝ := 1 / (200 * (n : ℝ)^2)
  refine ⟨2 * CD₂, by positivity, 1, zero_lt_one, le_rfl, E, ?_, le_rfl, ?_⟩
  · dsimp [E]
    positivity
  intro uIn _ V₀ _ Ωb rb φb _ _ ε hε cε S T DB Ω r φ D Ωε rε φε _ _
    γ γε inv R Φ scaled Θ Θε Ψ _ _ htransport p hp
  obtain ⟨_, hrepresentation, hboundary, hsource⟩ := htransport p hp
  let x := |p.1|
  let W := |b0Vchart n p.2|
  let b := uCurve cε Λ p.2
  let K := Real.sqrt (rε (b, p.2) / rε p) *
    (partialV D rε (b, p.2) / partialV D rε p)^2
  have hK : 0 ≤ K := mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
  rw [hrepresentation]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hK]
  calc
    _ ≤ CD₂ * ε * W * x^(-10 : ℝ) + CD₂ * ε * (x^(-2 - η) + W * x^(-10 : ℝ)) :=
      add_le_add hboundary hsource
    _ ≤ 2 * CD₂ * ε * (x^(-2 - η) + W * x^(-10 : ℝ)) := by
      have hbulk : 0 ≤ CD₂ * ε * x^(-2 - η) :=
        mul_nonneg (mul_nonneg hCD₂.le hε.1.le) (Real.rpow_nonneg (abs_nonneg _) _)
      linarith

end CriticalCollapse.Cond
