module

public import CriticalCollapse.Proofs.ExtOwnerA.BootstrapClosure
public import CriticalCollapse.Proofs.ExtOwnerA.ContinuationSource

@[expose] public section
namespace CriticalCollapse.ExtOwnerA
open Set P5a288

/-- Graph node P52G-CONT: canonical exponents depend only on n, so the
thresholds have no independent exponent parameter. Full N52 remains open. -/
theorem p52gCont_of_n52_canonical
    (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k)
    (Λ κ C_H : ℝ) (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H)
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
      (ContinuousOn (exteriorQ1 B m.domain b.radius m.radius w (1+Elem.b0c n^2/3) i) m.domain ∧
      ContinuousOn (exteriorQ2 B m.domain b.lapse m.lapse w (1+2*Elem.b0c n^2/3) i) m.domain ∧
      ContinuousOn (exteriorQ3 m.domain ψ (-ε) w i) m.domain ∧
      ContinuousOn (exteriorQ4 m.domain ψ (-ε) w i) m.domain) ∧
      (∀ u ∈ Icc uIn (-ε),
        exteriorQ1 B m.domain b.radius m.radius w (1+Elem.b0c n^2/3) i (u,0) =
          |((partialV B)^[i+2] b.radius) (u,0)|/|u|^(((i:ℝ)+1)*w+1+(1+Elem.b0c n^2/3)) ∧
        exteriorQ2 B m.domain b.lapse m.lapse w (1+2*Elem.b0c n^2/3) i (u,0) =
          |((partialV B)^[i+1] (fun p => Real.log (b.lapse p))) (u,0)|/|u|^((i:ℝ)*w+(1+2*Elem.b0c n^2/3)) ∧
        exteriorQ3 m.domain ψ (-ε) w i (u,0) = 0 ∧
        exteriorQ4 m.domain ψ (-ε) w i (u,0) = 0) ∧
      (exteriorQ1 B m.domain b.radius m.radius w (1+Elem.b0c n^2/3) i (-ε,0) =
          |((partialV B)^[i+2] b.radius) (-ε,0)|/ε^(((i:ℝ)+1)*w+1+(1+Elem.b0c n^2/3)) ∧
        exteriorQ2 B m.domain b.lapse m.lapse w (1+2*Elem.b0c n^2/3) i (-ε,0) =
          |((partialV B)^[i+1] (fun p => Real.log (b.lapse p))) (-ε,0)|/ε^((i:ℝ)*w+(1+2*Elem.b0c n^2/3)) ∧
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
        |((partialV m.domain)^[i+1] m.radius) (u,V)-((partialV B)^[i+1] b.radius) (u,0)| ≤ (1/2:ℝ)*V*|u|^(((i:ℝ)+1)*w+1+(1+Elem.b0c n^2/3)) ∧
        |((partialV m.domain)^[i] (fun p => Real.log (m.lapse p))) (u,V)-((partialV B)^[i] (fun p => Real.log (b.lapse p))) (u,0)| ≤ (1/2:ℝ)*V*|u|^((i:ℝ)*w+(1+2*Elem.b0c n^2/3)) ∧
        exteriorFluxU m.domain ψ (-ε) i (u,V) ≤ (1/2:ℝ)*V^2*|u|^(2*((i:ℝ)+1)*w) ∧
        exteriorEnergyV m.domain ψ (-ε) i (u,V) ≤ (1/2:ℝ)*V^2*|u|^(2*((i:ℝ)+1)*w)) := by
  obtain ⟨hδ₁,hδ₁₂,hδ₂⟩ := Bt233.bootstrap_exponents n hn
  exact p52gCont_of_n52 n k hn hk Λ κ C_H hΛ hκ hCH _ _ hδ₁ hδ₁₂ hδ₂

/-- Graph node #continuation-argument with canonical source exponents. -/
theorem mainPropositionAuxiliaryExteriorRegion_continuationArgument_of_n52_canonical
    (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k)
    (Λ κ C_H : ℝ) (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H)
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
      (ContinuousOn (exteriorQ1 B m.domain b.radius m.radius w (1+Elem.b0c n^2/3) i) m.domain ∧
      ContinuousOn (exteriorQ2 B m.domain b.lapse m.lapse w (1+2*Elem.b0c n^2/3) i) m.domain ∧
      ContinuousOn (exteriorQ3 m.domain ψ (-ε) w i) m.domain ∧
      ContinuousOn (exteriorQ4 m.domain ψ (-ε) w i) m.domain) ∧
      (∀ u ∈ Icc uIn (-ε),
        exteriorQ1 B m.domain b.radius m.radius w (1+Elem.b0c n^2/3) i (u,0) =
          |((partialV B)^[i+2] b.radius) (u,0)|/|u|^(((i:ℝ)+1)*w+1+(1+Elem.b0c n^2/3)) ∧
        exteriorQ2 B m.domain b.lapse m.lapse w (1+2*Elem.b0c n^2/3) i (u,0) =
          |((partialV B)^[i+1] (fun p => Real.log (b.lapse p))) (u,0)|/|u|^((i:ℝ)*w+(1+2*Elem.b0c n^2/3)) ∧
        exteriorQ3 m.domain ψ (-ε) w i (u,0) = 0 ∧
        exteriorQ4 m.domain ψ (-ε) w i (u,0) = 0) ∧
      (exteriorQ1 B m.domain b.radius m.radius w (1+Elem.b0c n^2/3) i (-ε,0) =
          |((partialV B)^[i+2] b.radius) (-ε,0)|/ε^(((i:ℝ)+1)*w+1+(1+Elem.b0c n^2/3)) ∧
        exteriorQ2 B m.domain b.lapse m.lapse w (1+2*Elem.b0c n^2/3) i (-ε,0) =
          |((partialV B)^[i+1] (fun p => Real.log (b.lapse p))) (-ε,0)|/ε^((i:ℝ)*w+(1+2*Elem.b0c n^2/3)) ∧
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
        |((partialV m.domain)^[i+1] m.radius) (u,V)-((partialV B)^[i+1] b.radius) (u,0)| ≤ (1/2:ℝ)*V*|u|^(((i:ℝ)+1)*w+1+(1+Elem.b0c n^2/3)) ∧
        |((partialV m.domain)^[i] (fun p => Real.log (m.lapse p))) (u,V)-((partialV B)^[i] (fun p => Real.log (b.lapse p))) (u,0)| ≤ (1/2:ℝ)*V*|u|^((i:ℝ)*w+(1+2*Elem.b0c n^2/3)) ∧
        exteriorFluxU m.domain ψ (-ε) i (u,V) ≤ (1/2:ℝ)*V^2*|u|^(2*((i:ℝ)+1)*w) ∧
        exteriorEnergyV m.domain ψ (-ε) i (u,V) ≤ (1/2:ℝ)*V^2*|u|^(2*((i:ℝ)+1)*w)) := by
  obtain ⟨hδ₁,hδ₁₂,hδ₂⟩ := Bt233.bootstrap_exponents n hn
  exact p52gCont_of_n52 n k hn hk Λ κ C_H hΛ hκ hCH _ _ hδ₁ hδ₁₂ hδ₂

/-- Graph node #bootstrap-closure with all endpoint clauses and canonical
source exponents. Cw is chosen before both thresholds and every datum. -/
theorem mainPropositionAuxiliaryExteriorRegion_bootstrapClosure_of_n52_canonical
    (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k)
    (Λ κ C_H : ℝ) (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H)
    : ∃ Cw : ℝ, 0 < Cw ∧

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
      (ContinuousOn (exteriorQ1 B m.domain b.radius m.radius w (1+Elem.b0c n^2/3) i) m.domain ∧
      ContinuousOn (exteriorQ2 B m.domain b.lapse m.lapse w (1+2*Elem.b0c n^2/3) i) m.domain ∧
      ContinuousOn (exteriorQ3 m.domain ψ (-ε) w i) m.domain ∧
      ContinuousOn (exteriorQ4 m.domain ψ (-ε) w i) m.domain) ∧
      (∀ u ∈ Icc uIn (-ε),
        exteriorQ1 B m.domain b.radius m.radius w (1+Elem.b0c n^2/3) i (u,0) =
          |((partialV B)^[i+2] b.radius) (u,0)|/|u|^(((i:ℝ)+1)*w+1+(1+Elem.b0c n^2/3)) ∧
        exteriorQ2 B m.domain b.lapse m.lapse w (1+2*Elem.b0c n^2/3) i (u,0) =
          |((partialV B)^[i+1] (fun p => Real.log (b.lapse p))) (u,0)|/|u|^((i:ℝ)*w+(1+2*Elem.b0c n^2/3)) ∧
        exteriorQ3 m.domain ψ (-ε) w i (u,0) = 0 ∧
        exteriorQ4 m.domain ψ (-ε) w i (u,0) = 0) ∧
      (exteriorQ1 B m.domain b.radius m.radius w (1+Elem.b0c n^2/3) i (-ε,0) =
          |((partialV B)^[i+2] b.radius) (-ε,0)|/ε^(((i:ℝ)+1)*w+1+(1+Elem.b0c n^2/3)) ∧
        exteriorQ2 B m.domain b.lapse m.lapse w (1+2*Elem.b0c n^2/3) i (-ε,0) =
          |((partialV B)^[i+1] (fun p => Real.log (b.lapse p))) (-ε,0)|/ε^((i:ℝ)*w+(1+2*Elem.b0c n^2/3)) ∧
        exteriorQ3 m.domain ψ (-ε) w i (-ε,0) = 0 ∧
        exteriorQ4 m.domain ψ (-ε) w i (-ε,0) = 0)),
    R ⊆ m.domain ∧
    (∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |((partialV m.domain)^[i+1] m.radius) (u,V)-((partialV B)^[i+1] b.radius) (u,0)| ≤
        V*|u|^(((i:ℝ)+1)*w+1+(1+Elem.b0c n^2/3)) ∧
      |((partialV m.domain)^[i] (fun p => Real.log (m.lapse p))) (u,V)-
        ((partialV B)^[i] (fun p => Real.log (b.lapse p))) (u,0)| ≤ V*|u|^((i:ℝ)*w+(1+2*Elem.b0c n^2/3)) ∧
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
  obtain ⟨Cw,hCw,hbound⟩ := mainPropositionAuxiliaryExteriorRegion_bootstrapClosure_of_n52
    n k hn hk Λ κ C_H hΛ hκ hCH
  obtain ⟨hδ₁,hδ₁₂,hδ₂⟩ := Bt233.bootstrap_exponents n hn
  exact ⟨Cw,hCw,hbound _ _ hδ₁ hδ₁₂ hδ₂⟩

end CriticalCollapse.ExtOwnerA
