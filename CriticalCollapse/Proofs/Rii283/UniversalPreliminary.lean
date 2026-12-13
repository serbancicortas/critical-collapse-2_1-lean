module

public import CriticalCollapse.Proofs.Rii283.Preliminary

@[expose] public section

namespace CriticalCollapse.Rii283.Universal

open Set MeasureTheory

/-- Graph node P:main-proposition-region-ii#preliminary-bounds-II
(arXiv v1 L.1604–1615;; exact export fix):
the full preliminary comparison and radius integral chain for arbitrary source fields.
A is fixed first; all cutoffs and constants depend only on n,|Λ|,A, before c,
uIn, the bootstrap corner, the containing domain, and fields. The source A3/A4
premises hold throughout the rectangle. With Prop. 3.1 A(n,|Λ|), the constants
have the node's C(n,|Λ|) scope. -/
theorem preliminaryBoundsII (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ gl > 0, ∃ gh > 0, ∃ dl > 0, ∃ dh > 0, ∃ Cr > 0, ∃ Cu > 0,
      ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ u v : ℝ, (u, v) ∈ regionII c Λ uIn →
      ∀ D : Set (ℝ × ℝ), ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      let B := regionIIUVRect c Λ uIn u v
      B ⊆ D →
      IsDoubleNullSolution 2 Λ D Ω2 r φ → HasCurveCData c Λ uIn D A Ω2 r φ →
      (∀ p ∈ B, |Ω2 p / partialV D r p - CriticalCollapse.gammaA c Λ p| ≤
        |p.1| ^ ((2 - alphaC c) / 2) *
          (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ (2 : ℝ))⁻¹) →
      (∀ p ∈ B, |partialV D r p - CriticalCollapse.dvRA c Λ p| ≤
        |p.1| ^ ((2 - alphaC c) / 2) *
          (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2))) →
      ∀ p ∈ B,
        let W := (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ (2 : ℝ))⁻¹
        let T := 1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2)
        let P := |p.1| ^ (c ^ 2) * |p.2| ^ (-c ^ 2)
        let γ := Ω2 p / partialV D r p
        let I := ∫ t in vCurve c Λ p.1..p.2, Ω2 (p.1, t) * r (p.1, t)
        (gl * W ≤ γ ∧ γ ≤ gh * W) ∧
        (dl * T ≤ partialV D r p ∧ partialV D r p ≤ dh * T) ∧
        (Ω2 p = γ * partialV D r p ∧ gl * dl * P ≤ Ω2 p ∧ Ω2 p ≤ gh * dh * P) ∧
        |r p + p.1 / 2| ≤ Cr * |p.1| ^ (c ^ 2 + 2) ∧
        |partialU D r p + 1 / 2| ≤ A * |p.1| ^ (2 : ℕ) + |Λ| / 2 * I ∧
        A * |p.1| ^ (2 : ℕ) + |Λ| / 2 * I ≤ Cu * |p.1| ^ (2 : ℕ) := by
  exact Rii283.preliminaryBoundsII_of_curveData n hn Λ hΛ A hA

end CriticalCollapse.Rii283.Universal
