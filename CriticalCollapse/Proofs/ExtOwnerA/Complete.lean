module

public import CriticalCollapse.Proofs.ExtOwnerA.N52
public import CriticalCollapse.Proofs.ExtOwnerA.Canonical

@[expose] public section
namespace CriticalCollapse.ExtOwnerA
open Set P5a288

/-- Graph node P52G-CONT (P52-GAPS section 2.5): full exterior inclusion,
classical solution, uniqueness and all four half-constant bounds. Every
predecessor, including the complete N52 conclusion, is supplied internally. -/
theorem p52gCont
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
  obtain ⟨U,Vstar,hU,hU1,hV,hV1,H⟩ := p52gCont_of_n52
    n k hn hk Λ κ C_H hΛ hκ hCH δ₁ δ₂ hδ₁ hδ₁₂ hδ₂
  refine ⟨U,Vstar,hU,hU1,hV,hV1,?_⟩
  intro uIn ε T S hε hεin huIn hT hTV hS b y hy hy0 hy1 m hmax
  exact H uIn ε T S hε hεin huIn hT hTV hS b y hy hy0 hy1 m hmax
    (gtContN52_auxiliary hε hεin hT hS b hy hy0 hy1 m)

/-- Graph node P:main-proposition-auxiliary-exterior-region#continuation-argument
(source L2126): full exterior continuation with classical regularity,
uniqueness and all four improved bounds, with no open predecessor. -/
theorem mainPropositionAuxiliaryExteriorRegion_continuationArgument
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
  obtain ⟨U,Vstar,hU,hU1,hV,hV1,H⟩ := mainPropositionAuxiliaryExteriorRegion_continuationArgument_of_n52
    n k hn hk Λ κ C_H hΛ hκ hCH δ₁ δ₂ hδ₁ hδ₁₂ hδ₂
  refine ⟨U,Vstar,hU,hU1,hV,hV1,?_⟩
  intro uIn ε T S hε hεin huIn hT hTV hS b y hy hy0 hy1 m hmax
  exact H uIn ε T S hε hεin huIn hT hTV hS b y hy hy0 hy1 m hmax
    (gtContN52_auxiliary hε hεin hT hS b hy hy0 hy1 m)

/-- Graph node P:main-proposition-auxiliary-exterior-region#bootstrap-closure
(source L2126): full-domain original bootstrap bounds and every endpoint
clause, including forcing. The endpoint coefficient precedes both deltas,
all thresholds, fields, endpoints and epsilon. No predecessor is assumed. -/
theorem mainPropositionAuxiliaryExteriorRegion_bootstrapClosure
    (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k)
    (Λ κ C_H : ℝ) (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H)
    : ∃ Cw : ℝ, 0 < Cw ∧ ∀ δ₁ δ₂ : ℝ,
    1 < δ₁ → δ₁ < δ₂ → δ₂ < Elem.b0c n^2+1 →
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
    R ⊆ m.domain ∧
    (∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |((partialV m.domain)^[i+1] m.radius) (u,V)-((partialV B)^[i+1] b.radius) (u,0)| ≤
        V*|u|^(((i:ℝ)+1)*w+1+δ₁) ∧
      |((partialV m.domain)^[i] (fun p => Real.log (m.lapse p))) (u,V)-
        ((partialV B)^[i] (fun p => Real.log (b.lapse p))) (u,0)| ≤ V*|u|^((i:ℝ)*w+δ₂) ∧
      exteriorFluxU m.domain ψ (-ε) i (u,V) ≤ V^2*|u|^(2*((i:ℝ)+1)*w) ∧
      exteriorEnergyV m.domain ψ (-ε) i (u,V) ≤ V^2*|u|^(2*((i:ℝ)+1)*w)) ∧
    (∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |((partialV m.domain)^[i+1] m.radius) (u,V)-((partialV B)^[i+1] b.radius) (u,0)| ≤
        Cw*V*|u|^(((i:ℝ)+2)*w+1) ∧
      |((partialV m.domain)^[i] (fun p => Real.log (m.lapse p))) (u,V)-
        ((partialV B)^[i] (fun p => Real.log (b.lapse p))) (u,0)| ≤ Cw*V*|u|^(((i:ℝ)+1)*w) ∧
      exteriorFluxU m.domain ψ (-ε) i (u,V) ≤ Cw*V^2*|u|^(2*((i:ℝ)+1)*w) ∧
      exteriorEnergyV m.domain ψ (-ε) i (u,V) ≤ Cw*V^2*|u|^(2*((i:ℝ)+1)*w) ∧
      |Cm232.renormalizedForcing {v | (v,V) ∈ m.domain} m.domain m.radius ψ i (u,V)| ≤
        Cw*V*|u|^(((i:ℝ)+2)*w-1)) := by
  obtain ⟨Cw,hCw,H⟩ := mainPropositionAuxiliaryExteriorRegion_bootstrapClosure_of_n52
    n k hn hk Λ κ C_H hΛ hκ hCH
  refine ⟨Cw,hCw,?_⟩
  intro δ₁ δ₂ hδ₁ hδ₁₂ hδ₂
  obtain ⟨U,Vstar,hU,hU1,hV,hV1,H⟩ := H δ₁ δ₂ hδ₁ hδ₁₂ hδ₂
  refine ⟨U,Vstar,hU,hU1,hV,hV1,?_⟩
  intro uIn ε T S hε hεin huIn hT hTV hS b y hy hy0 hy1 m hmax
  exact H uIn ε T S hε hεin huIn hT hTV hS b y hy hy0 hy1 m hmax
    (gtContN52_auxiliary hε hεin hT hS b hy hy0 hy1 m)

end CriticalCollapse.ExtOwnerA
