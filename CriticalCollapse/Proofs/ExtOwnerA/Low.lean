module

public import CriticalCollapse.Proofs.P5a288.Low

@[expose] public section
namespace CriticalCollapse.ExtOwnerA
open Set P5a288

/-- Graph node P:main-proposition-auxiliary-exterior-region#pointwise-dv-phi-low
(source L2131–2134): H3 and the full-rectangle A4 bound give every scalar
jet increment through order k-1. The positive coefficient is chosen before
the background strip, epsilon, auxiliary solution and evaluation point.
All derivatives are the frozen within-domain derivatives. -/
theorem mainPropositionAuxiliaryExteriorRegion_pointwiseDvPhiLow
    (n k : ℕ) (C_H C : ℝ) (hCH : 0 ≤ C_H) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 < K ∧
    ∀ (Λ uIn ε T S : ℝ) (Ω2 r φ : ℝ × ℝ → ℝ) (y : ℝ → ℝ),
    0 < ε → ε < -uIn → |uIn| ≤ 1 → 0 < T → T ≤ 1 → 0 < S →
    IsDoubleNullSolution k Λ (Icc uIn (-ε) ×ˢ Icc (-S) 0) Ω2 r φ →
    (∀ u ∈ Icc uIn (-ε), ∀ j : ℕ, 1 ≤ j → j ≤ k →
      |((partialV (Icc uIn (-ε) ×ˢ Icc (-S) 0))^[j] φ) (u,0)| ≤
        C_H*|u|^((j:ℝ)*(Elem.b0c n^2+1))) →
    ContDiffOn ℝ (k+1:ℕ) y (Icc 0 T) → y 0 = r (-ε,0) →
    derivWithin y (Icc 0 T) 0 = Data223.backgroundJet S ε r 1 →
    ∀ m : Data223.AuxiliaryDevelopment k Λ uIn ε T S Ω2 r φ y,
    Icc uIn (-ε) ×ˢ Icc 0 T ⊆ m.domain →
    (∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      P5a288.exteriorEnergyV m.domain
        (Ren227.renormalizedScalarField k (Icc uIn (-ε) ×ˢ Icc (-S) 0) φ m.scalar)
        (-ε) i (u,V) ≤ C*V^2*|u|^(2*((i:ℝ)+1)*(Elem.b0c n^2+1))) →
    ∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |((partialV m.domain)^[i] m.scalar) (u,V) -
        ((partialV (Icc uIn (-ε) ×ˢ Icc (-S) 0))^[i] φ) (u,0)| ≤
          K*V*|u|^(((i:ℝ)+1)*(Elem.b0c n^2+1)) := by
  refine ⟨C+1+(k+1)*C_H, by positivity, ?_⟩
  intro Λ uIn ε T S Ω2 r φ y hε hεin huIn hT hT1 hS hs h3 hy hy0 hy1 m hfull hA4
  exact P5a288.mainPropositionAuxiliaryExteriorRegion_pointwiseDvPhiLow_of_a4
    n k C_H C hCH hC hε hεin huIn hT hT1 hS hs h3 hy hy0 hy1 m hfull hA4

/-- Graph node P:main-proposition-auxiliary-exterior-region#pointwise-dv-phi-low
(source L2131–2134): conditional node export from the complete bootstrap
closure conclusion, stated directly including original A1–A4, their w-endpoint
versions and F. No projection of the open predecessor is silently assumed. -/
theorem mainPropositionAuxiliaryExteriorRegion_pointwiseDvPhiLow_of_inputs
    (n k : ℕ) (C_H C : ℝ) (hCH : 0 ≤ C_H) (hC : 0 ≤ C)
    {Λ uIn ε T S δ₁ δ₂ : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ} {y : ℝ → ℝ}
    (hε : 0 < ε) (hεin : ε < -uIn) (huIn : |uIn| ≤ 1)
    (hT : 0 < T) (hT1 : T ≤ 1) (hS : 0 < S)
    (hs : IsDoubleNullSolution k Λ (Icc uIn (-ε) ×ˢ Icc (-S) 0) Ω2 r φ)
    (h3 : ∀ u ∈ Icc uIn (-ε), ∀ j : ℕ, 1 ≤ j → j ≤ k →
      |((partialV (Icc uIn (-ε) ×ˢ Icc (-S) 0))^[j] φ) (u,0)| ≤
        C_H*|u|^((j:ℝ)*(Elem.b0c n^2+1)))
    (hy : ContDiffOn ℝ (k+1:ℕ) y (Icc 0 T))
    (hy0 : y 0 = r (-ε,0))
    (hy1 : derivWithin y (Icc 0 T) 0 = Data223.backgroundJet S ε r 1)
    (m : Data223.AuxiliaryDevelopment k Λ uIn ε T S Ω2 r φ y)
    (bootstrapClosure :
      (Icc uIn (-ε) ×ˢ Icc 0 T ⊆ m.domain) ∧
      (∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
        |((partialV m.domain)^[i+1] m.radius) (u,V) -
          ((partialV (Icc uIn (-ε) ×ˢ Icc (-S) 0))^[i+1] r) (u,0)| ≤
            V*|u|^(((i:ℝ)+1)*(Elem.b0c n^2+1)+1+δ₁) ∧
        |((partialV m.domain)^[i] (fun p => Real.log (m.lapse p))) (u,V) -
          ((partialV (Icc uIn (-ε) ×ˢ Icc (-S) 0))^[i] (fun p => Real.log (Ω2 p))) (u,0)| ≤
            V*|u|^((i:ℝ)*(Elem.b0c n^2+1)+δ₂) ∧
        exteriorFluxU m.domain
          (Ren227.renormalizedScalarField k (Icc uIn (-ε) ×ˢ Icc (-S) 0) φ m.scalar)
          (-ε) i (u,V) ≤ V^2*|u|^(2*((i:ℝ)+1)*(Elem.b0c n^2+1)) ∧
        exteriorEnergyV m.domain
          (Ren227.renormalizedScalarField k (Icc uIn (-ε) ×ˢ Icc (-S) 0) φ m.scalar)
          (-ε) i (u,V) ≤ V^2*|u|^(2*((i:ℝ)+1)*(Elem.b0c n^2+1))) ∧
      (∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
        |((partialV m.domain)^[i+1] m.radius) (u,V) -
          ((partialV (Icc uIn (-ε) ×ˢ Icc (-S) 0))^[i+1] r) (u,0)| ≤
            C*V*|u|^(((i:ℝ)+2)*(Elem.b0c n^2+1)+1) ∧
        |((partialV m.domain)^[i] (fun p => Real.log (m.lapse p))) (u,V) -
          ((partialV (Icc uIn (-ε) ×ˢ Icc (-S) 0))^[i] (fun p => Real.log (Ω2 p))) (u,0)| ≤
            C*V*|u|^(((i:ℝ)+1)*(Elem.b0c n^2+1)) ∧
        exteriorFluxU m.domain
          (Ren227.renormalizedScalarField k (Icc uIn (-ε) ×ˢ Icc (-S) 0) φ m.scalar)
          (-ε) i (u,V) ≤ C*V^2*|u|^(2*((i:ℝ)+1)*(Elem.b0c n^2+1)) ∧
        exteriorEnergyV m.domain
          (Ren227.renormalizedScalarField k (Icc uIn (-ε) ×ˢ Icc (-S) 0) φ m.scalar)
          (-ε) i (u,V) ≤ C*V^2*|u|^(2*((i:ℝ)+1)*(Elem.b0c n^2+1)) ∧
        |Cm232.renormalizedForcing {v | (v,V) ∈ m.domain} m.domain m.radius
          (Ren227.renormalizedScalarField k (Icc uIn (-ε) ×ˢ Icc (-S) 0) φ m.scalar)
          i (u,V)| ≤ C*V*|u|^(((i:ℝ)+2)*(Elem.b0c n^2+1)-1))) :
    ∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |((partialV m.domain)^[i] m.scalar) (u,V) -
        ((partialV (Icc uIn (-ε) ×ˢ Icc (-S) 0))^[i] φ) (u,0)| ≤
          (C+1+(k+1)*C_H)*V*|u|^(((i:ℝ)+1)*(Elem.b0c n^2+1)) := by
  apply mainPropositionAuxiliaryExteriorRegion_pointwiseDvPhiLow_of_a4 n k C_H C hCH hC
    hε hεin huIn hT hT1 hS hs h3 hy hy0 hy1 m bootstrapClosure.1
  intro u hu V hV i hi
  exact (bootstrapClosure.2.2 u hu V hV i hi).2.2.2.1


end CriticalCollapse.ExtOwnerA
