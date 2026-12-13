module

public import CriticalCollapse.Proofs.RiiOwnerC.Extension

@[expose] public section

namespace CriticalCollapse.RiiOwnerC

open Set

/-- Analytic assembly for #extension-to-C0-minus (arXiv v1 L.1880):
from the six pure-V extension clauses, smoothness and local positive radius,
construct the actual frozen one-sided C3/C4/C3 solution, for either c sign.
All five equations and lapse positivity at the cone are proved conclusions.
The quantitative source bounds and complete predecessor assembly are separate. -/
theorem extensionToC0Minus_of_frozen_clauses {n : ℕ} (hn : 4 ≤ n) {c Λ uIn : ℝ}
    (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n))
    (hΛ : Λ < 0) {Ω2 r φ : ℝ × ℝ → ℝ}
    (hSmooth : ∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ (regionIIV n c Λ uIn) Ω2 r φ)
    (hRadius : ∀ u1 : ℝ, u1 < 0 →
      ∀ V1 ∈ Ioo (coordV n (vCurve c Λ u1)) 0,
      ∃ b > 0, ∀ p ∈ Icc uIn u1 ×ˢ Ico V1 0, b ≤ r p)
    (hPureV : ∀ j : ℕ, 1 ≤ j → j ≤ 3 →
      (∃ F : ℝ × ℝ → ℝ, ContinuousOn F (regionIIV n c Λ uIn ∪ coneC0Minus uIn) ∧
        EqOn F (B0.reg41PureVWord (regionIIV n c Λ uIn) j φ) (regionIIV n c Λ uIn)) ∧
      (∃ F : ℝ × ℝ → ℝ, ContinuousOn F (regionIIV n c Λ uIn ∪ coneC0Minus uIn) ∧
        EqOn F (B0.reg41PureVWord (regionIIV n c Λ uIn) j
          (fun p => Real.log (Ω2 p))) (regionIIV n c Λ uIn))) :
    ∃ Ω2' r' φ' : ℝ × ℝ → ℝ,
      EqOn Ω2' Ω2 (regionIIV n c Λ uIn) ∧
      EqOn r' r (regionIIV n c Λ uIn) ∧
      EqOn φ' φ (regionIIV n c Λ uIn) ∧
      IsDoubleNullSolution 3 Λ
        (regionIIV n c Λ uIn ∪ coneC0Minus uIn) Ω2' r' φ' := by
  have h := reg41Inputs_of_frozen_clauses hn hcn hSmooth hRadius hPureV
  simpa only [b0Region_eq_regionIIV hn hcn, b0Cone_eq_coneC0Minus] using
    extensionToC0Minus_of_reg41Inputs hn hΛ h

end CriticalCollapse.RiiOwnerC
