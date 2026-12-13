module

public import CriticalCollapse.Proofs.Fb241.Full

@[expose] public section
namespace CriticalCollapse.Fb241
open Set

/-- Graph node P52G-FB (P52-GAPS L90–99; source L2069–2072):
the actual Taylor-renormalized commuted forcing obeys the source bound
for every 0 ≤ i ≤ k-1 and every point of Q. Constants are chosen before
epsilon, both bootstrap exponents, the fields and Q. The only estimate
premises are source characteristic data and A1–A2; all LR and forcing
estimates are proved. Classical derivatives remain within their domains. -/
theorem p52gFb
    (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k) (Λ κ C_H : ℝ)
    (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H) :
    let w := Elem.b0c n^2+1
    ∃ C_PA U : ℝ, 0 < C_PA ∧ 0 < U ∧ U ≤ 1/2 ∧
      ∀ uIn ε : ℝ, 0 < ε → ε < -uIn → |uIn| ≤ U →
      ∀ T S : ℝ, 0 < T → T ≤ 1 → 0 < S →
      ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      let B := Icc uIn (-ε) ×ˢ Icc (-S) 0
      IsDoubleNullSolution k Λ B Ω2 r φ →
      (∀ u ∈ Icc uIn (-ε), ∀ j : ℕ, 1 ≤ j → j ≤ k →
        |((partialV B)^[j] φ) (u,0)| ≤ C_H*|u|^((j:ℝ)*w)) →
      (∀ u ∈ Icc uIn (-ε), ∀ j ≤ k,
        |Cm232.mixedV (Icc uIn (-ε)) B j φ (u,0)| ≤ C_H*|u|^((j:ℝ)*w-1)) →
      (∀ u ∈ Icc uIn (-ε), |r (u,0)+u/2| ≤ C_H*|u|^(w+1)) →
      (∀ u ∈ Icc uIn (-ε), |partialU B r (u,0)+1/2| ≤ C_H*|u|^w) →
      (∀ u ∈ Icc uIn (-ε),
        |partialV B r (u,0)-(κ/2)*|u|^(w+1)| ≤
          C_H*|u|^(w+1)*|u|^(2-Elem.b0alpha n)) →
      (∀ u ∈ Icc uIn (-ε), ∀ i ≤ k,
        |((partialV B)^[i] r) (u,0)| ≤ C_H*|u|^((i:ℝ)*w+1)) →
      (∀ u ∈ Icc uIn (-ε), ∀ j ≤ k,
        |partialU B ((partialV B)^[j] r) (u,0)| ≤ C_H*|u|^((j:ℝ)*w)) →
      (∀ u ∈ Icc uIn (-ε),
        C_H⁻¹*|u|^(w-1) ≤ Ω2 (u,0) ∧ Ω2 (u,0) ≤ C_H*|u|^(w-1)) →
      (∀ u ∈ Icc uIn (-ε), ∀ j : ℕ, 1 ≤ j → j ≤ k-1 →
        |((partialV B)^[j] (fun p => Real.log (Ω2 p))) (u,0)| ≤
          C_H*|u|^((j:ℝ)*w)) →
      ∀ y : ℝ → ℝ, ContDiffOn ℝ (k+1:ℕ) y (Icc 0 T) →
      y 0 = r (-ε,0) →
      derivWithin y (Icc 0 T) 0 = Data223.backgroundJet S ε r 1 →
      ∀ m : Data223.AuxiliaryDevelopment k Λ uIn ε T S Ω2 r φ y,
      ∀ δ₁ δ₂ : ℝ, 1 < δ₁ → δ₁ < δ₂ → δ₂ < w →
      ∀ a ∈ Icc uIn (-ε), ∀ t ∈ Icc 0 T,
      (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, (u,V) ∈ m.domain) →
      (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
        |((partialV m.domain)^[i+1] m.radius) (u,V) -
          ((partialV B)^[i+1] r) (u,0)| ≤ V*|u|^(((i:ℝ)+1)*w+1+δ₁)) →
      (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
        |((partialV m.domain)^[i] (fun p => Real.log (m.lapse p))) (u,V) -
          ((partialV B)^[i] (fun p => Real.log (Ω2 p))) (u,0)| ≤
            V*|u|^((i:ℝ)*w+δ₂)) →
      ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
        |Cm232.renormalizedForcing {v | (v,V) ∈ m.domain} m.domain m.radius
          (Ren227.renormalizedScalarField k B φ m.scalar) i (u,V)| ≤
            C_PA*V*|u|^(((i:ℝ)+1)*w+δ₁-1) := by
  dsimp only
  obtain ⟨C,U,hC,hU,hU1,hbound⟩ :=
    mainPropositionAuxiliaryExteriorRegion_preliminaryAuxEstimates n k hn hk Λ κ C_H hΛ hκ hCH
  refine ⟨C,U,hC,hU,hU1,?_⟩
  intro uIn ε hε hεin huIn T S hT hT1 hS Ω2 r φ hs h3 h4 h5 h6 h7 h8 h9 h10 h12
    y hy hy0 hy1 m δ₁ δ₂ hδ₁ hδ₁₂ hδ₂ a ha t ht hrect hA1 hA2 u hu V hV i hi
  obtain ⟨_,_,_,_,_,_,_,_,_,hF⟩ :=
    hbound uIn ε hε hεin huIn T S hT hT1 hS Ω2 r φ hs
      h3 h4 h5 h6 h7 h8 h9 h10 h12 y hy hy0 hy1 m δ₁ δ₂ hδ₁ hδ₁₂ hδ₂ a ha t ht hrect hA1 hA2 u hu V hV
  exact hF i hi

end CriticalCollapse.Fb241
