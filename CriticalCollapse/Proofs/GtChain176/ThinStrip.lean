module

public import CriticalCollapse.Proofs.Gt10Fix169.Main

@[expose] public section
namespace CriticalCollapse.GtChain176
open Set Goursat GtCore148 Gt10Fix169

/-- Graph node GT-11: the uniform thin-strip
existence, uniqueness and persistence conclusion of GT-10, with the width
specified by the first-order data norm, independent of k, in any quadrant. -/
theorem gt11 {Λ r₀ u₀ u₁ v₀ v₁ : ℝ} {XB XL : ℝ → ℝ × ℝ × ℝ}
    (hu : u₀ ≠ u₁) (hv : v₀ ≠ v₁) (hr₀ : 0 < r₀)
    (hcorner : XB u₀ = XL v₀)
    (hrdata : ∀ v ∈ uIcc v₀ v₁, 2*r₀ ≤ (XL v).1)
    (k : ℕ) (hk : 2 ≤ k)
    (hXB : ContDiffOn ℝ k XB (uIcc u₀ u₁))
    (hXL : ContDiffOn ℝ k XL (uIcc v₀ v₁))
    (hrB : ContDiffOn ℝ (k+1 : ℕ) (fun u => (XB u).1) (uIcc u₀ u₁))
    (hrL : ContDiffOn ℝ (k+1 : ℕ) (fun v => (XL v).1) (uIcc v₀ v₁))
    (hRayB : ∀ u ∈ uIcc u₀ u₁, edgeRay (uIcc u₀ u₁) XB u = 0)
    (hRayL : ∀ v ∈ uIcc v₀ v₁, edgeRay (uIcc v₀ v₁) XL v = 0) :
    ∃ a > 0,
      a = aStarGT10 |Λ| r₀ |v₁-v₀| (gt10DataNorm u₀ u₁ v₀ v₁ XB XL) ∧
      (∀ Λbar' r₀' b' D' : ℝ, 0 ≤ Λbar' → Λbar' ≤ |Λ| →
        r₀ ≤ r₀' → 0 ≤ b' → b' ≤ |v₁-v₀| → 0 ≤ D' →
        D' ≤ gt10DataNorm u₀ u₁ v₀ v₁ XB XL → a ≤ aStarGT10 Λbar' r₀' b' D') ∧
      (|u₁-u₀| ≤ a →
        ∃ X : ℝ × ℝ → ℝ × ℝ × ℝ,
          IsDoubleNullSolution k Λ (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁)
            (fun p => Real.exp (X p).2.1) (fun p => (X p).1) (fun p => (X p).2.2) ∧
          (∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, r₀ ≤ (X p).1) ∧
          (∀ v ∈ uIcc v₀ v₁, X (u₀,v) = XL v) ∧
          (∀ u ∈ uIcc u₀ u₁, X (u,v₀) = XB u) ∧
          ∀ Ω r φ : ℝ × ℝ → ℝ,
            IsDoubleNullSolution k Λ (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) Ω r φ →
            (∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, r₀ ≤ r p) →
            (∀ v ∈ uIcc v₀ v₁, Ω (u₀,v) = Real.exp (XL v).2.1 ∧
              r (u₀,v) = (XL v).1 ∧ φ (u₀,v) = (XL v).2.2) →
            (∀ u ∈ uIcc u₀ u₁, Ω (u,v₀) = Real.exp (XB u).2.1 ∧
              r (u,v₀) = (XB u).1 ∧ φ (u,v₀) = (XB u).2.2) →
            ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁,
              Ω p = Real.exp (X p).2.1 ∧ r p = (X p).1 ∧ φ p = (X p).2.2) :=
  Gt10Fix169.gt10 hu hv hr₀ hcorner hrdata k hk hXB hXL hrB hrL hRayB hRayL

/-- Graph node GT-11 ( and L.312): the same uniform
thin-strip conclusion with the two null directions exchanged. -/
theorem gt11_exchanged {Λ r₀ u₀ u₁ v₀ v₁ : ℝ} {XB XL : ℝ → ℝ × ℝ × ℝ}
    (hu : u₀ ≠ u₁) (hv : v₀ ≠ v₁) (hr₀ : 0 < r₀)
    (hcorner : XB u₀ = XL v₀)
    (hrdata : ∀ u ∈ uIcc u₀ u₁, 2*r₀ ≤ (XB u).1)
    (k : ℕ) (hk : 2 ≤ k)
    (hXB : ContDiffOn ℝ k XB (uIcc u₀ u₁))
    (hXL : ContDiffOn ℝ k XL (uIcc v₀ v₁))
    (hrB : ContDiffOn ℝ (k+1 : ℕ) (fun u => (XB u).1) (uIcc u₀ u₁))
    (hrL : ContDiffOn ℝ (k+1 : ℕ) (fun v => (XL v).1) (uIcc v₀ v₁))
    (hRayB : ∀ u ∈ uIcc u₀ u₁, edgeRay (uIcc u₀ u₁) XB u = 0)
    (hRayL : ∀ v ∈ uIcc v₀ v₁, edgeRay (uIcc v₀ v₁) XL v = 0) :
    ∃ a > 0,
      a = aStarGT10 |Λ| r₀ |u₁-u₀| (gt10DataNorm u₀ u₁ v₀ v₁ XB XL) ∧
      (∀ Λbar' r₀' b' D' : ℝ, 0 ≤ Λbar' → Λbar' ≤ |Λ| →
        r₀ ≤ r₀' → 0 ≤ b' → b' ≤ |u₁-u₀| → 0 ≤ D' →
        D' ≤ gt10DataNorm u₀ u₁ v₀ v₁ XB XL → a ≤ aStarGT10 Λbar' r₀' b' D') ∧
      (|v₁-v₀| ≤ a →
        ∃ X : ℝ × ℝ → ℝ × ℝ × ℝ,
          IsDoubleNullSolution k Λ (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁)
            (fun p => Real.exp (X p).2.1) (fun p => (X p).1) (fun p => (X p).2.2) ∧
          (∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, r₀ ≤ (X p).1) ∧
          (∀ v ∈ uIcc v₀ v₁, X (u₀,v) = XL v) ∧
          (∀ u ∈ uIcc u₀ u₁, X (u,v₀) = XB u) ∧
          ∀ Ω r φ : ℝ × ℝ → ℝ,
            IsDoubleNullSolution k Λ (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) Ω r φ →
            (∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, r₀ ≤ r p) →
            (∀ v ∈ uIcc v₀ v₁, Ω (u₀,v) = Real.exp (XL v).2.1 ∧
              r (u₀,v) = (XL v).1 ∧ φ (u₀,v) = (XL v).2.2) →
            (∀ u ∈ uIcc u₀ u₁, Ω (u,v₀) = Real.exp (XB u).2.1 ∧
              r (u,v₀) = (XB u).1 ∧ φ (u,v₀) = (XB u).2.2) →
            ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁,
              Ω p = Real.exp (X p).2.1 ∧ r p = (X p).1 ∧ φ p = (X p).2.2) :=
  Gt10Fix169.gt10_exchanged hu hv hr₀ hcorner hrdata k hk hXB hXL hrB hrL hRayB hRayL

end CriticalCollapse.GtChain176
