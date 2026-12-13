module

public import CriticalCollapse.Proofs.ExtOwnerC.FullConvergence
public import CriticalCollapse.Proofs.ExtOwnerC.ConvExport

@[expose] public section
namespace CriticalCollapse.ExtOwnerC
open Set P51x289

/-- Graph node P:main-proposition-exterior-region#convergence-and-limit-solution
(main-2026-12-04 L2288): the complete classical solution, four local
convergences, quantitative compact rates and incoming matching for the
actual family. Complete P53G-CONV is proved internally. -/
theorem mainPropositionExteriorRegion_convergenceAndLimitSolution_closed
    (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k) (Λ κ C_H χ η₁ η₂ η₃ η₄ : ℝ)
    (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H)
    (hχ : 0 < χ) (hη₃ : 0 < η₃) (hη₃₁ : η₃ < η₁) (hη₁₂ : η₁ < η₂)
    (hη₂₄ : η₂ < η₄) (hη₄ : η₄ < Elem.b0c n^2+1-χ) :
    ∃ U Vstar : ℝ, 0 < U ∧ U ≤ 1/2 ∧ 0 < Vstar ∧ Vstar ≤ 1 ∧
    ∀ a T : ℝ, a < 0 → |a| ≤ U → 0 < T → T ≤ Vstar →
    ∀ B : ExteriorBackground k n Λ κ C_H a,
    ∀ F : ExteriorAuxiliaryFamily B T,
    ∃ ΩE rE φE : ℝ × ℝ → ℝ,
      IsDoubleNullSolution k Λ (exterior a T) ΩE rE φE ∧
      localCkLimit (k) a T F.lapse ΩE ∧
      localCkLimit (k+1) a T F.radius rE ∧
      localCkLimit (k) a T F.scalar φE ∧
      localCkLimit (k) a T (fun ε p => Real.log (F.lapse ε p)) (fun p => Real.log (ΩE p)) ∧
      (∀ ε₀ : ℝ, 0 < ε₀ → ε₀ < -a → ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      let K := exteriorAux a ε₀ T
      ∀ j : ℕ, ∀ p ∈ K,
        (j ≤ k → ‖iteratedFDerivWithin ℝ j (F.lapse ε) K p-iteratedFDerivWithin ℝ j ΩE K p‖ ≤ C₀*ε^χ) ∧
        (j ≤ k+1 → ‖iteratedFDerivWithin ℝ j (F.radius ε) K p-iteratedFDerivWithin ℝ j rE K p‖ ≤ C₀*ε^χ) ∧
        (j ≤ k → ‖iteratedFDerivWithin ℝ j (F.scalar ε) K p-iteratedFDerivWithin ℝ j φE K p‖ ≤ C₀*ε^χ)) ∧
      (∀ u ∈ Ico a 0, ΩE (u,0) = B.lapse (u,0) ∧ rE (u,0) = B.radius (u,0) ∧ φE (u,0) = B.scalar (u,0)) := by
  obtain ⟨U,V,hU,hU1,hV,hV1,hconv⟩ :=
    p53gConv_complete n k hn hk Λ κ C_H χ η₁ η₂ η₃ η₄
      hΛ hκ hCH hχ hη₃ hη₃₁ hη₁₂ hη₂₄ hη₄
  refine ⟨U,V,hU,hU1,hV,hV1,?_⟩
  intro a T ha haU hT hTV B F
  exact mainPropositionExteriorRegion_convergenceAndLimitSolution_of_inputs
    k Λ a T χ η₄ B.domain B.lapse B.radius B.scalar F.lapse F.radius F.scalar
    (hconv a T ha haU hT hTV B F)

end CriticalCollapse.ExtOwnerC
