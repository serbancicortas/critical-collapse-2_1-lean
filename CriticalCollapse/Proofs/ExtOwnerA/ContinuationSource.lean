module

public import CriticalCollapse.Proofs.ExtOwnerA.ContinueSource

@[expose] public section
namespace CriticalCollapse.ExtOwnerA
open Set P5a288

/-- Graph node P:main-proposition-auxiliary-exterior-region#continuation-argument:
all analytic improvements are discharged; the only remaining graph input
is the complete GT-CONT-N52 extension conclusion. -/
theorem mainPropositionAuxiliaryExteriorRegion_continuationArgument_of_n52
    (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k)
    (Λ κ C_H : ℝ) (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H)
    (δ₁ δ₂ : ℝ)
    (hδ₁ : 1 < δ₁) (hδ₁₂ : δ₁ < δ₂) (hδ₂ : δ₂ < Elem.b0c n^2+1)
    :
    ∃ U Vstar : ℝ, 0 < U ∧ U ≤ 1/2 ∧
      0 < Vstar ∧ Vstar ≤ 1 ∧
    ∀ uIn ε T S : ℝ, 0 < ε → ε < -uIn → |uIn| ≤ U →
      0 < T → T ≤ Vstar → 0 < S →
    ∀ b : ExteriorCharacteristicData n k Λ κ C_H uIn ε S,
    ∀ y : ℝ → ℝ, ContDiffOn ℝ (k+1:ℕ) y (Icc 0 T) →
      y 0 = b.radius (-ε,0) →
      derivWithin y (Icc 0 T) 0 = Data223.backgroundJet S ε b.radius 1 →
    ∀ m : Data223.AuxiliaryDevelopment k Λ uIn ε T S b.lapse b.radius b.scalar y,
      LocRi191.IsMaximalBackwardDevelopment m →
    let B := Icc uIn (-ε) ×ˢ Icc (-S) 0
    let R := Icc uIn (-ε) ×ˢ Icc 0 T
    let w := Elem.b0c n^2+1
    let ψ := Ren227.renormalizedScalarField k B b.scalar m.scalar
    ∀ (_hGTContN52 : ∀ i ≤ k-1,
      (ContinuousOn (exteriorQ1 B m.domain b.radius m.radius w δ₁ i) m.domain ∧
      ContinuousOn (exteriorQ2 B m.domain b.lapse m.lapse w δ₂ i) m.domain ∧
      ContinuousOn (exteriorQ3 m.domain ψ (-ε) w i) m.domain ∧
      ContinuousOn (exteriorQ4 m.domain ψ (-ε) w i) m.domain) ∧
      (∀ u ∈ Icc uIn (-ε),
        exteriorQ1 B m.domain b.radius m.radius w δ₁ i (u,0) =
          |((partialV B)^[i+2] b.radius) (u,0)|/|u|^(((i:ℝ)+1)*w+1+δ₁) ∧
        exteriorQ2 B m.domain b.lapse m.lapse w δ₂ i (u,0) =
          |((partialV B)^[i+1] (fun p => Real.log (b.lapse p))) (u,0)|/|u|^((i:ℝ)*w+δ₂) ∧
        exteriorQ3 m.domain ψ (-ε) w i (u,0) = 0 ∧
        exteriorQ4 m.domain ψ (-ε) w i (u,0) = 0) ∧
      (exteriorQ1 B m.domain b.radius m.radius w δ₁ i (-ε,0) =
          |((partialV B)^[i+2] b.radius) (-ε,0)|/ε^(((i:ℝ)+1)*w+1+δ₁) ∧
        exteriorQ2 B m.domain b.lapse m.lapse w δ₂ i (-ε,0) =
          |((partialV B)^[i+1] (fun p => Real.log (b.lapse p))) (-ε,0)|/ε^((i:ℝ)*w+δ₂) ∧
        exteriorQ3 m.domain ψ (-ε) w i (-ε,0) = 0 ∧
        exteriorQ4 m.domain ψ (-ε) w i (-ε,0) = 0)),
    R ⊆ m.domain ∧ IsDoubleNullSolution k Λ R m.lapse m.radius m.scalar ∧
      ContDiffOn ℝ k m.scalar R ∧
      ContDiffOn ℝ k (fun p => Real.log (m.lapse p)) R ∧
      ContDiffOn ℝ (k+1:ℕ) m.radius R ∧
      (∀ m' : Data223.AuxiliaryDevelopment k Λ uIn ε T S b.lapse b.radius b.scalar y,
        R ⊆ m'.domain → ∀ p ∈ R,
          m'.lapse p = m.lapse p ∧ m'.radius p = m.radius p ∧ m'.scalar p = m.scalar p) ∧
      (∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
        |((partialV m.domain)^[i+1] m.radius) (u,V)-((partialV B)^[i+1] b.radius) (u,0)| ≤ (1/2:ℝ)*V*|u|^(((i:ℝ)+1)*w+1+δ₁) ∧
        |((partialV m.domain)^[i] (fun p => Real.log (m.lapse p))) (u,V)-((partialV B)^[i] (fun p => Real.log (b.lapse p))) (u,0)| ≤ (1/2:ℝ)*V*|u|^((i:ℝ)*w+δ₂) ∧
        exteriorFluxU m.domain ψ (-ε) i (u,V) ≤ (1/2:ℝ)*V^2*|u|^(2*((i:ℝ)+1)*w) ∧
        exteriorEnergyV m.domain ψ (-ε) i (u,V) ≤ (1/2:ℝ)*V^2*|u|^(2*((i:ℝ)+1)*w)) := by
  exact p52gCont_of_n52 n k hn hk Λ κ C_H hΛ hκ hCH δ₁ δ₂ hδ₁ hδ₁₂ hδ₂

end CriticalCollapse.ExtOwnerA
