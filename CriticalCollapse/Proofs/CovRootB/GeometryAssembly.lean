module

public import CriticalCollapse.Proofs.CovRootB.Branches
public import Mathlib.Analysis.Calculus.FDeriv.Congr

@[expose] public section
namespace CriticalCollapse.CovRootB
open Set

/-- Graph node COV-ROOT#locally-naked (COVERING L.342): transfer the full
outgoing boundary segment and positive expansion from the constructed zero
member to every maximal development. Equality on the development suffices
for equality of the frozen within-domain partial derivatives. -/
theorem covRoot_locallyNaked_allMax_of_inputs
    {Λ rIn vStar : ℝ} {phiZero : ℝ → ℝ}
    {D0 : Set (ℝ × ℝ)} {O0 r0 psi0 : ℝ × ℝ → ℝ}
    (hB0_MAIN : D0 ≠ domainOfDependence rIn ∧ ∀ p ∈ D0, 0 < partialV D0 r0 p)
    (hCOV_CUT0 : vStar < 2 * rIn)
    (hB0_BDRY : (vStar, vStar) ∈ centerEndpoint D0 ∧
      closure D0 \ D0 = {vStar} ×ˢ Icc vStar (2 * rIn))
    (hB0_ALLMAX : ∀ (D : Set (ℝ × ℝ)) (O r psi : ℝ × ℝ → ℝ),
      IsMaximalDevelopment 3 Λ rIn phiZero D O r psi →
      D = D0 ∧ EqOn O O0 D0 ∧ EqOn r r0 D0 ∧ EqOn psi psi0 D0) :
    ∀ (D : Set (ℝ × ℝ)) (O r psi : ℝ × ℝ → ℝ),
      IsMaximalDevelopment 3 Λ rIn phiZero D O r psi → IsLocallyNaked rIn D r := by
  intro D O r psi hm
  obtain ⟨hD, _, hr, _⟩ := hB0_ALLMAX D O r psi hm
  subst D
  apply covRoot_locallyNaked_of_inputs ⟨hB0_MAIN.1, ?_⟩ hCOV_CUT0 hB0_BDRY
  intro p hp
  unfold partialV
  rw [fderivWithin_congr' hr hp]
  exact hB0_MAIN.2 p hp

end CriticalCollapse.CovRootB
