module

public import CriticalCollapse.Proofs.P51x289.Geometry

@[expose] public section
namespace CriticalCollapse.P51x289
open Set

/-- Graph node P:main-proposition-exterior-region#smallness-choice
(L1845, L2256; P51-E3-ROWS Corr-9; P51E3-CLOSE C5): finitely many
independent positive source thresholds have a common positive refinement.
For an absolute H7 coefficient C the refinement enforces the relative
smallness (2C/kappa) U^(2-alpha)<1. Every choice precedes u_in and V0. -/
theorem mainPropositionExteriorRegion_smallnessChoice_of_thresholds
    (n : ℕ) (hn : 4 ≤ n) (κ C U_A V_A U_C V_C U_E V_E : ℝ)
    (hκ : 0 < κ) (hC : 0 < C)
    (hUA : 0 < U_A) (hVA : 0 < V_A) (hUC : 0 < U_C) (hVC : 0 < V_C)
    (hUE : 0 < U_E) (hVE : 0 < V_E) :
    ∃ U V : ℝ, 0 < U ∧ 0 < V ∧
      U ≤ U_A ∧ V ≤ V_A ∧ U ≤ U_C ∧ V ≤ V_C ∧ U ≤ U_E ∧ V ≤ V_E ∧
      (2*C/κ)*U^(2-Elem.b0alpha n) < 1 := by
  let β := 2-Elem.b0alpha n
  have hβ : 0 < β := (Elem.b0Par_two_sub_alpha n hn).2.1
  let T := (κ/(4*C))^(1/β)
  have hT : 0 < T := by dsimp [T]; positivity
  have hpow : T^β = κ/(4*C) := by
    dsimp [T]
    rw [← Real.rpow_mul (by positivity)]
    have he : (1/β)*β = (1:ℝ) := by field_simp
    rw [he,Real.rpow_one]
  let U := min U_A (min U_C (min U_E T))
  let V := min V_A (min V_C V_E)
  have hU : 0 < U := by dsimp [U]; positivity
  have hV : 0 < V := by dsimp [V]; positivity
  have hU1 : U ≤ U_A := min_le_left _ _
  have hU2 : U ≤ U_C := (min_le_right _ _).trans (min_le_left _ _)
  have hU3 : U ≤ U_E := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hUT : U ≤ T := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hV1 : V ≤ V_A := min_le_left _ _
  have hV2 : V ≤ V_C := (min_le_right _ _).trans (min_le_left _ _)
  have hV3 : V ≤ V_E := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨U,V,hU,hV,hU1,hV1,hU2,hV2,hU3,hV3,?_⟩
  have hh := Real.rpow_le_rpow hU.le hUT hβ.le
  rw [hpow] at hh
  have he : (4*C)*(κ/(4*C)) = κ := by field_simp
  rw [div_mul_eq_mul_div]
  apply (div_lt_iff₀ hκ).2
  have hb := mul_le_mul_of_nonneg_left hh (show 0 ≤ 4*C by positivity)
  nlinarith

end CriticalCollapse.P51x289
