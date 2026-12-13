module

public import CriticalCollapse.Proofs.P51x289.Bootstrap
public import CriticalCollapse.Proofs.P51x289.Low

@[expose] public section
namespace CriticalCollapse.P51x289
open Set

/-- Graph node P:main-proposition-exterior-region#difference-pointwise-low
(main-2026-12-04.tex L2263–2266): the entire open bootstrap predecessor's
conclusion is explicit. The other source input is precisely the vanishing
normal jets supplied by the landed difference-system. Regularity is Ck
within the actual rectangle, as inherited from the two auxiliary solutions. -/
theorem mainPropositionExteriorRegion_differencePointwiseLow_of_inputs
    (n k : ℕ) {uIn ε V₀ χ η₁ η₂ η₃ η₄ C_PRE : ℝ}
    {Ωδ rδ φδ Ωε rε φε : ℝ × ℝ → ℝ}
    (hε : 0 < ε) (hV₀ : 0 < V₀) :
    let D := Icc uIn (-ε) ×ˢ Icc 0 V₀
    let w := Elem.b0c n^2+1
    let Φ := fun p => φδ p-φε p
    let R := fun p => rδ p-rε p
    let L := fun p => Ωδ p-Ωε p
    let Λℓ := fun p => Real.log (Ωδ p)-Real.log (Ωε p)
    let F := Cm232.differenceForcing D rδ rε φε
    UniqueDiffOn ℝ D → ContDiffOn ℝ k Φ D →
    (∀ u ∈ Icc uIn (-ε), ∀ j ≤ k, ((partialV D)^[j] Φ) (u,0) = 0) →
    (hDifferenceBootstrap : (∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 V₀, ∀ i : ℕ, i+1 ≤ k →
      |((partialV D)^[i+1] R) (u,V)| ≤ ε^χ*V*|u|^(((i:ℝ)+1)*w+1+η₁) ∧
      |((partialV D)^[i] Λℓ) (u,V)| ≤ ε^χ*V*|u|^((i:ℝ)*w+η₂) ∧
      incomingDifferenceEnergy D Φ uIn ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₃) ∧
      outgoingDifferenceEnergy D Φ ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₄) ∧
      |((partialV D)^[i] R) (u,V)| ≤ C_PRE*ε^χ*V^2*|u|^(((i:ℝ)+1)*w+1+η₁) ∧
      |((partialV D)^[i] L) (u,V)| ≤ C_PRE*ε^χ*V*|u|^((i:ℝ)*w+(w-1)+η₂) ∧
      |Cm232.mixedV (Icc uIn (-ε)) D i R (u,V)| ≤ C_PRE*ε^χ*V^2*|u|^(((i:ℝ)+1)*w+η₂) ∧
      |((partialV D)^[i] F) (u,V)| ≤ C_PRE*ε^χ*V*|u|^(((i:ℝ)+1)*w+η₁-1))) →
    ∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 V₀, ∀ i : ℕ, i+1 ≤ k →
      |((partialV D)^[i] Φ) (u,V)| ≤ ε^χ*V^(3/2:ℝ)*|u|^((i:ℝ)*w+η₄) := by
  dsimp only
  intro hD hΦ hzero hDifferenceBootstrap
  apply mainPropositionExteriorRegion_differencePointwiseLow_of_a4 hε hV₀ hD hΦ hzero
  intro u hu V hV i hi
  exact (hDifferenceBootstrap u hu V hV i hi).2.2.2.1

end CriticalCollapse.P51x289
