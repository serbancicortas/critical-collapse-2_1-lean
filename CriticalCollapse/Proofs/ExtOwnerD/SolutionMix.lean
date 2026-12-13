module

public import CriticalCollapse.Proofs.ExtOwnerD.BoundaryMix
public import CriticalCollapse.Proofs.ExtOwnerD.RestrictedEquations

@[expose] public section
namespace CriticalCollapse.ExtOwnerD
open Set

/-- Graph node P52P-MIX, application
to a positive-radius classical development: the restricted equations are
derived internally from the solution. Only the full B1–B7 data remain. -/
theorem p52pMix_on_positive_solution (k : ℕ) (Λ β C_H : ℝ) (hC : 1 ≤ C_H) :
    ∃ H₁ : ℝ, 0 < H₁ ∧
    ∀ (I J : Set ℝ), I.OrdConnected → J.OrdConnected →
    I.Nontrivial → J.Nontrivial → (0:ℝ) ∈ J →
    (∀ u ∈ I, u < 0) → ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    IsDoubleNullSolution k Λ (I ×ˢ J) Ω2 r φ →
    (∀ p ∈ I ×ˢ J, 0 < r p) →
    let D := I ×ˢ J
    let jet := fun f i u => ((partialV D)^[i] f) (u,0)
    let mix := fun f i u => Cm232.mixedV I D i f (u,0)
    (∀ u ∈ I,
      |partialU D φ (u,0)| ≤ C_H*|u|⁻¹ ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |jet φ j u| ≤ C_H*|u|^((j:ℝ)*β)) ∧
      (C_H⁻¹*|u| ≤ r (u,0) ∧ r (u,0) ≤ C_H*|u|) ∧
      (C_H⁻¹ ≤ -partialU D r (u,0) ∧ -partialU D r (u,0) ≤ C_H) ∧
      (C_H⁻¹*|u|^(β+1) ≤ partialV D r (u,0) ∧ partialV D r (u,0) ≤ C_H*|u|^(β+1)) ∧
      (∀ i : ℕ, 2 ≤ i → i ≤ k+1 → |jet r i u| ≤ C_H*|u|^((i:ℝ)*β+1)) ∧
      (C_H⁻¹*|u|^(β-1) ≤ Ω2 (u,0) ∧ Ω2 (u,0) ≤ C_H*|u|^(β-1)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |jet (fun p => Real.log (Ω2 p)) j u| ≤ C_H*|u|^((j:ℝ)*β))) →
    ∀ u ∈ I,
      (∀ i ≤ k+1, |mix r i u| ≤ H₁*|u|^((i:ℝ)*β)) ∧
      (∀ j ≤ k, |mix φ j u| ≤ H₁*|u|^((j:ℝ)*β-1)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k →
        |mix (fun p => Real.log (Ω2 p)) j u| ≤ H₁*|u|^((j:ℝ)*β-1)) := by
  obtain ⟨H,hH,hMix⟩ := p52pMix k Λ β C_H hC
  refine ⟨H,hH,?_⟩
  intro I J hI hJ hIn hJn h0 hneg Ω2 r φ hs hrpos
  dsimp only
  intro hB
  exact hMix I J hI hJ hIn hJn h0 hneg Ω2 r φ hs hB
    (fun u hu => restricted_mixed_hierarchy hI hJ hIn hJn hs hrpos ⟨hu,h0⟩)

end CriticalCollapse.ExtOwnerD
