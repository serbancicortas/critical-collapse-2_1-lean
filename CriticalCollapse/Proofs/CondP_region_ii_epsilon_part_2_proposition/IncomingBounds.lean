module

public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.FrozenDefinitions
public import CriticalCollapse.Proofs.RrChainD.TerminalTraceConvergence

@[expose] public section

namespace CriticalCollapse.Cond

open Set RrChainD

set_option autoImplicit false

/-- The outgoing scalar trace and the remainder-free incoming derivative comparison
control the scalar value on the initial cone. The three derivative bounds on that
cone follow from the closed-strip Bondi bounds. The constant is fixed before the
perturbation parameter and uses only a compact segment of the background cone. -/
theorem regionIIEpsilonPart2_frozenIncomingBounds
    {P_full : Set (ℝ × ℝ)} {uIn Vmin α η C : ℝ} {rBgV φBgV : ℝ × ℝ → ℝ}
    (hu : -1 ≤ uIn) (hη : η ≤ 2) (hWeight : 0 < 2-α-η)
    (hC : 0 ≤ C) (hrBg : DifferentiableOn ℝ rBgV P_full)
    (hφBg : DifferentiableOn ℝ φBgV P_full)
    (hBgSlice : ∀ V ∈ Icc Vmin 0, (uIn,V) ∈ P_full) :
    ∃ C_in > (0 : ℝ), ∀ {S2T : Set (ℝ × ℝ)} {uEps VEps tildeVEps ε : ℝ}
      {tildeV : ℝ → ℝ} {rTε φTε : ℝ × ℝ → ℝ},
      uIn ≤ uEps → uEps < 0 → Vmin ≤ VEps → 0 ≤ ε → ε ≤ 1 → |tildeVEps| ≤ 1 →
      DifferentiableOn ℝ rTε S2T → DifferentiableOn ℝ φTε S2T →
      SurjOn tildeV (Icc VEps 0) (Icc tildeVEps 0) →
      (∀ u ∈ Icc uIn uEps, ∀ V ∈ Icc VEps 0, (u,V) ∈ P_full ∧ (u,tildeV V) ∈ S2T) →
      (∀ V ∈ Icc VEps 0,
        rTε (uEps,tildeV V) = rBgV (uEps,V) ∧
        φTε (uEps,tildeV V) = (1-ε) * φBgV (uEps,V)) →
      (∀ u ∈ Icc uIn uEps, ∀ V ∈ Icc VEps 0,
        |lapseGammaBar S2T rTε (u,tildeV V) - lapseGammaBar P_full rBgV (u,V)| ≤
          C * ε * |u|^(2-η) ∧
        |partialU S2T φTε (u,tildeV V) - (1-ε) * partialU P_full φBgV (u,V)| ≤
          C * ε * |u|^(1-α-η)) →
      (∀ W ∈ Icc tildeVEps 0,
        |bondiDr1 S2T rTε φTε (uIn,W)| ≤
          C * (|uIn|^(-1 : ℝ) + |W|^(1/2 : ℝ) * |uIn|^(-20 : ℝ)) ∧
        |bondiDr2 S2T rTε φTε (uIn,W)| ≤
          C * (|uIn|^(-2 : ℝ) + |W|^(1/2 : ℝ) * |uIn|^(-20 : ℝ)) ∧
        |bondiDr3 S2T rTε φTε (uIn,W)| ≤
          C * (|uIn|^(-3 : ℝ) + |W|^(1/2 : ℝ) * |uIn|^(-20 : ℝ))) →
      (∀ W ∈ Icc tildeVEps 0,
            |φTε (uIn,W)| ≤ C_in ∧ |bondiDr1 S2T rTε φTε (uIn,W)| ≤ C_in ∧
            |bondiDr2 S2T rTε φTε (uIn,W)| ≤ C_in ∧ |bondiDr3 S2T rTε φTε (uIn,W)| ≤ C_in) := by
  have hCont : ContinuousOn (fun V : ℝ => φBgV (uIn,V)) (Icc Vmin 0) :=
    hφBg.continuousOn.comp (by fun_prop) hBgSlice
  obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image hCont.abs
  let A := max M 0 + C / (2-α-η)
  let D := C * (|uIn|^(-1 : ℝ) + |uIn|^(-2 : ℝ) + |uIn|^(-3 : ℝ) + |uIn|^(-20 : ℝ))
  have hA : 0 ≤ A := add_nonneg (le_max_right _ _) (div_nonneg hC hWeight.le)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨1 + A + D, by linarith, ?_⟩
  intro S2T uEps VEps tildeVEps ε tildeV rTε φTε hut ht hVmin he he₁ hWidth
    hrT hφT hSurj hPairs hTerm hDiff hBondi W hW
  obtain ⟨V,hV,rfl⟩ := hSurj hW
  have hScalar := (strip2_terminalRadiusScalarShifts hut ht hu he hC hη hWeight
    hrT hrBg hφT hφBg (fun u hu' => (hPairs u hu' V hV).2)
    (fun u hu' => (hPairs u hu' V hV).1) (hTerm V hV).1 (hTerm V hV).2
    (fun u hu' => (hDiff u hu' V hV).1) (fun u hu' => (hDiff u hu' V hV).2)).2
  have hφBound : |φBgV (uIn,V)| ≤ max M 0 :=
    (hM (mem_image_of_mem _ ⟨hVmin.trans hV.1,hV.2⟩)).trans (le_max_left _ _)
  have hScaled : |(1-ε) * φBgV (uIn,V)| ≤ max M 0 := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr he₁)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans hφBound
  have hValue : |φTε (uIn,tildeV V)| ≤ A := by
    calc
      _ ≤ |φTε (uIn,tildeV V) - (1-ε) * φBgV (uIn,V)| +
          |(1-ε) * φBgV (uIn,V)| := by
        convert abs_add_le (φTε (uIn,tildeV V) - (1-ε) * φBgV (uIn,V))
          ((1-ε) * φBgV (uIn,V)) using 1
        ring_nf
      _ ≤ A := by
        have h := div_le_div_of_nonneg_right (mul_le_of_le_one_right hC he₁) hWeight.le
        dsimp only [A]
        linarith only [hScalar,h,hScaled]
  have hW₁ : |tildeV V| ^ (1/2 : ℝ) ≤ 1 := by
    apply Real.rpow_le_one (abs_nonneg _)
    · calc
        |tildeV V| = -(tildeV V) := abs_of_nonpos hW.2
        _ ≤ -tildeVEps := neg_le_neg hW.1
        _ = |tildeVEps| := (abs_of_nonpos (hW.1.trans hW.2)).symm
        _ ≤ 1 := hWidth
    · norm_num
  have hRem := mul_le_mul_of_nonneg_right hW₁ (Real.rpow_nonneg (abs_nonneg uIn) (-20 : ℝ))
  rw [one_mul] at hRem
  have hD1 := Real.rpow_nonneg (abs_nonneg uIn) (-1 : ℝ)
  have hD2 := Real.rpow_nonneg (abs_nonneg uIn) (-2 : ℝ)
  have hD3 := Real.rpow_nonneg (abs_nonneg uIn) (-3 : ℝ)
  obtain ⟨h₁,h₂,h₃⟩ := hBondi (tildeV V) hW
  have hD' : D ≤ 1 + A + D := by linarith
  refine ⟨hValue.trans (by linarith), h₁.trans (?_ : _ ≤ D) |>.trans hD',
    h₂.trans (?_ : _ ≤ D) |>.trans hD', h₃.trans (?_ : _ ≤ D) |>.trans hD'⟩
  all_goals
    dsimp only [D]
    apply mul_le_mul_of_nonneg_left _ hC
    linarith only [hRem,hD1,hD2,hD3]

end CriticalCollapse.Cond

#print axioms CriticalCollapse.Cond.regionIIEpsilonPart2_frozenIncomingBounds
