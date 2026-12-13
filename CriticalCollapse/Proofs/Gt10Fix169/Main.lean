module

public import CriticalCollapse.Proofs.Gt10Fix169.Norm

@[expose] public section
namespace CriticalCollapse.Gt10Fix169
open Set Goursat GGGou2 GtCore148

/-- Graph node GT-10 (G10-1/G10-2): for arbitrary
admissible data on the characteristic rectangle (r ≥ 2r₀ on the data edge, Cᵏ data,
Cᵏ⁺¹ radius, corner agreement, (Ray u) on B and (Ray v) on L), the width a_* > 0
is the explicit function `aStarGT10` of |Λ|, r₀, the long side b = |v₁-v₀| and the
sup norm of the data and their tangential derivatives (no k); it is monotone in each
of these parameters. If the short side satisfies a ≤ a_*, there is a Cᵏ solution of the
full system on Q with r ≥ r₀ taking the data, and it is unique among all such solutions. -/
theorem gt10 {Λ r₀ u₀ u₁ v₀ v₁ : ℝ} {XB XL : ℝ → ℝ × ℝ × ℝ}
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
              Ω p = Real.exp (X p).2.1 ∧ r p = (X p).1 ∧ φ p = (X p).2.2) := by
  obtain ⟨hD,-,-,hLb,hL'b⟩ := gt10DataNorm_facts hu hv hk hXB hXL
  obtain ⟨a,ha,hae,hmono⟩ := gt10_width |Λ| r₀ |v₁-v₀| (gt10DataNorm u₀ u₁ v₀ v₁ XB XL)
    (abs_nonneg _) hr₀ (abs_nonneg _) hD
  refine ⟨a,ha,hae,fun Λbar' r₀' b' D' h1 h2 h3 h4 h5 h6 h7 =>
    hmono Λbar' r₀' b' D' h1 h2 h3 h4 h5 h6 h7,fun hshort => ?_⟩
  exact GtCore148.gt10 hu hv le_rfl hr₀ hD (gt10_goursatData hu hv hk hXB hXL hcorner)
    hLb hL'b hrdata le_rfl (hae ▸ hshort) k hk hXB hXL hrB hrL hRayB hRayL

/-- Graph node GT-10 ("the roles of a and b may be
exchanged"): the same statement with the u-side long (b = |u₁-u₀|, data radius bound
on B) and the v-side short (|v₁-v₀| ≤ a_*), in the original null coordinates. -/
theorem gt10_exchanged {Λ r₀ u₀ u₁ v₀ v₁ : ℝ} {XB XL : ℝ → ℝ × ℝ × ℝ}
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
              Ω p = Real.exp (X p).2.1 ∧ r p = (X p).1 ∧ φ p = (X p).2.2) := by
  obtain ⟨hD,-,-,hLb,hL'b⟩ := gt10DataNorm_facts hu hv hk hXB hXL
  obtain ⟨a,ha,hae,hmono⟩ := gt10_width |Λ| r₀ |u₁-u₀| (gt10DataNorm u₀ u₁ v₀ v₁ XB XL)
    (abs_nonneg _) hr₀ (abs_nonneg _) hD
  refine ⟨a,ha,hae,fun Λbar' r₀' b' D' h1 h2 h3 h4 h5 h6 h7 =>
    hmono Λbar' r₀' b' D' h1 h2 h3 h4 h5 h6 h7,fun hshort => ?_⟩
  have hdat := gt10_goursatData hv hu hk hXL hXB hcorner.symm
  rw [gt10DataNorm_swap] at hdat
  obtain ⟨-,-,-,hBb,hB'b⟩ := gt10DataNorm_facts hv hu hk hXL hXB
  rw [gt10DataNorm_swap] at hBb hB'b
  exact GtCore148.gt10_exchanged hu hv le_rfl hr₀ hD hdat hBb hB'b hrdata le_rfl
    (hae ▸ hshort) k hk hXB hXL hrB hrL hRayB hRayL

end CriticalCollapse.Gt10Fix169
