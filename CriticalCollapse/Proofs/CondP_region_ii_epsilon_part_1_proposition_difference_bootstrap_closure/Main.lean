module

public import CriticalCollapse.Proofs.Skel.O2_BOOT
public import CriticalCollapse.Proofs.Skel.P_region_ii_epsilon_part_1_proposition_improve_a1_a2_energy
public import CriticalCollapse.Proofs.Skel.P_region_ii_epsilon_part_1_proposition_improve_a3_gamma
public import CriticalCollapse.Proofs.Skel.P_region_ii_epsilon_part_1_proposition_improve_a4_dvr
public import CriticalCollapse.Proofs.Skel.P_region_ii_epsilon_part_1_proposition_difference_bootstrap_closure
import CriticalCollapse.Proofs.NCData.Regions

@[expose] public section

namespace CriticalCollapse.Cond

open Set Elem Geom NCData O2Chain

set_option autoImplicit false

set_option linter.unusedVariables false in
/-- Assemble the four printed estimates on the full first strip. The target
interface supplies the full-strip bootstrap bound and the solution-specific
improvement estimates. O2-BOOT supplies the uniform cutoffs for each `η`,
which also work for the target's independently quantified constants.
The matching curve lies in the full strip up to its terminal outgoing edge,
regardless of where the strip meets the outgoing data seam `v = uEps ε`. -/
theorem P_region_ii_epsilon_part_1_proposition_difference_bootstrap_closure_of_skel
    (h_O2_BOOT : Skel.O2_BOOT)
    (h_P_region_ii_epsilon_part_1_proposition_improve_a1_a2_energy :
      Skel.P_region_ii_epsilon_part_1_proposition_improve_a1_a2_energy)
    (h_P_region_ii_epsilon_part_1_proposition_improve_a3_gamma :
      Skel.P_region_ii_epsilon_part_1_proposition_improve_a3_gamma)
    (h_P_region_ii_epsilon_part_1_proposition_improve_a4_dvr :
      Skel.P_region_ii_epsilon_part_1_proposition_improve_a4_dvr) :
    Skel.P_region_ii_epsilon_part_1_proposition_difference_bootstrap_closure := by
  unfold Skel.P_region_ii_epsilon_part_1_proposition_difference_bootstrap_closure
  intro n hn Λ hΛ c α
  obtain ⟨η₀, hη₀, hηCap, hCutoffs⟩ := h_O2_BOOT n hn Λ hΛ
  refine ⟨η₀, hη₀, hηCap, ?_⟩
  intro η hη
  obtain ⟨_, _, _, _, _, _, U, hU, E, hE, hECap, _⟩ := hCutoffs η hη
  intro θ C₀ hC₀ Cb₁ hCb₁ Cb₂ hCb₂ C₃ hC₃ C₄ hC₄ M₁ M₂ M₃ M₄
  let C := M₁ / 2 + M₂ / 2 + C₃ + C₄
  have hM₁ : 0 < M₁ := mul_pos (by norm_num) hCb₁
  have hM₂ : 0 < M₂ := mul_pos (by norm_num) hCb₂
  refine ⟨C, by dsimp only [C]; positivity, U, hU, E, hE, hECap, ?_⟩
  intro uIn huIn V₀ hV₀ Ωb rb φb hBackground hCenter ε hε cε S T DB r
    D Ωε rε φε hSD hSolution γε γ dvε dv inv R Φ E₁ E₂ β₁ β₂ d₁ d₂ ℓ bootstrap
    hBootstrap hEnergy hGamma hRadius
  have hεPos : 0 < ε := hε.1
  have hnReal : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hCapOne : 1 / (200 * (n : ℝ)^2) ≤ 1 := by
    apply (div_le_one (by positivity)).2
    nlinarith [sq_nonneg ((n : ℝ) - 4)]
  have hεOne : ε < 1 :=
    ((lt_min_iff.mp hε.2).1.trans_le hECap).trans_le hCapOne
  have hcε : cε ≠ 0 :=
    mul_ne_zero (sub_pos.mpr hεOne).ne' (b0Par_c_pos n hn).ne'
  have hEndNeg := uEps_neg hεPos
  have hEdgeNeg := vCurveEps_neg c Λ ε (uEps ε) hΛ hcε hEndNeg
  have hCurveEq (u : ℝ) : vCurve cε Λ u = vCurveEps c Λ ε u := by
    simp only [vCurveEps, vCurve, neg_mul]
    rfl
  have hCurve (u : ℝ) (hu : u ∈ Icc uIn (uEps ε)) :
      (u, vCurve cε Λ u) ∈ S := by
    rw [hCurveEq]
    have hAbs : |uEps ε| ≤ |u| := by
      rw [abs_of_neg hEndNeg, abs_of_neg (hu.2.trans_lt hEndNeg)]
      exact neg_le_neg hu.2
    have hExpo : 0 ≤ 1 + alphaEps c ε / (cEps c ε)^2 := by
      unfold alphaEps
      positivity
    have hCurveEdge : vCurveEps c Λ ε u ≤ vCurveEps c Λ ε (uEps ε) := by
      unfold vCurveEps
      exact mul_le_mul_of_nonpos_left (Real.rpow_le_rpow (abs_nonneg _) hAbs hExpo)
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.rpow_nonneg (by norm_num) _))
          (Real.rpow_nonneg (abs_nonneg _) _))
    exact ⟨⟨hu.1, hu.2, le_rfl, hCurveEdge.trans hEdgeNeg.le⟩, hCurveEdge⟩
  have hPast : IsBPast S S := ⟨Subset.rfl, fun _ _ _ hq _ => hq⟩
  intro p hp
  obtain ⟨hEnergy₁, hEnergy₂⟩ := hEnergy S hPast hCurve hBootstrap p hp
  refine ⟨hEnergy₁.trans ?_, hEnergy₂.trans ?_, (hGamma p hp).trans ?_,
    (hRadius p hp).trans ?_⟩
  all_goals
    gcongr
    dsimp only [C]
    linarith

end CriticalCollapse.Cond

#print axioms CriticalCollapse.Cond.P_region_ii_epsilon_part_1_proposition_difference_bootstrap_closure_of_skel
