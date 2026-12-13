module

public import CriticalCollapse.Proofs.ExtOwnerB.AuxiliaryLanded
public import CriticalCollapse.Proofs.SealP52.Monotonicity

@[expose] public section
namespace CriticalCollapse.SealP52
open Set P5a288

/-- Graph node P:main-proposition-auxiliary-exterior-region (L1985–1988):
the landed auxiliary theorem extends to every positive background coefficient.
All constants are chosen before the background, collar and epsilon, and all
conclusion clauses are preserved directly. -/
theorem auxiliaryExteriorRegion_positiveCoefficient
    (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k)
    (Λ κ C_H δ₁ δ₂ : ℝ) (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 0 < C_H)
    (hδ₁ : 1 < δ₁) (hδ₁₂ : δ₁ < δ₂) (hδ₂ : δ₂ < Elem.b0c n^2+1) :
    ∃ Cw Clow Cdu Ctop Clapse Cr C_PA U Vstar : ℝ,
    0 < Cw ∧
    0 < Clow ∧ 0 < Cdu ∧ 0 < Ctop ∧ 0 < Clapse ∧ 0 < Cr ∧
    0 < C_PA ∧ 0 < U ∧ U ≤ 1/2 ∧ 0 < Vstar ∧ Vstar ≤ 1 ∧
    ∀ uIn ε T S : ℝ, 0 < ε → ε < -uIn → |uIn| ≤ U →
      0 < T → T ≤ Vstar → 0 < S →
    ∀ b : ExteriorCharacteristicData n k Λ κ C_H uIn ε S,
    let B := Icc uIn (-ε) ×ˢ Icc (-S) 0
    let R := Icc uIn (-ε) ×ˢ Icc 0 T
    let w := Elem.b0c n^2+1
    ∃ y : ℝ → ℝ, ∃ m : Data223.AuxiliaryDevelopment k Λ uIn ε T S b.lapse b.radius b.scalar y,
    ContDiffOn ℝ (k+1:ℕ) y (Icc 0 T) ∧ y 0 = b.radius (-ε,0) ∧
    derivWithin y (Icc 0 T) 0 = Data223.backgroundJet S ε b.radius 1 ∧
    (R ⊆ m.domain) ∧ IsDoubleNullSolution k Λ R m.lapse m.radius m.scalar ∧
    ContDiffOn ℝ k m.scalar R ∧ ContDiffOn ℝ k (fun p => Real.log (m.lapse p)) R ∧
    ContDiffOn ℝ (k+1:ℕ) m.radius R ∧
    (R ⊆ m.domain ∧
      (∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
        |((partialV m.domain)^[i+1] m.radius) (u,V)-((partialV B)^[i+1] b.radius) (u,0)| ≤ V*|u|^(((i:ℝ)+1)*w+1+δ₁) ∧
        |((partialV m.domain)^[i] (fun p => Real.log (m.lapse p))) (u,V)-
          ((partialV B)^[i] (fun p => Real.log (b.lapse p))) (u,0)| ≤ V*|u|^((i:ℝ)*w+δ₂) ∧
        exteriorFluxU m.domain (Ren227.renormalizedScalarField k B b.scalar m.scalar) (-ε) i (u,V) ≤ V^2*|u|^(2*((i:ℝ)+1)*w) ∧
        exteriorEnergyV m.domain (Ren227.renormalizedScalarField k B b.scalar m.scalar) (-ε) i (u,V) ≤ V^2*|u|^(2*((i:ℝ)+1)*w)) ∧
      (∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
        |((partialV m.domain)^[i+1] m.radius) (u,V)-((partialV B)^[i+1] b.radius) (u,0)| ≤ Cw*V*|u|^(((i:ℝ)+2)*w+1) ∧
        |((partialV m.domain)^[i] (fun p => Real.log (m.lapse p))) (u,V)-
          ((partialV B)^[i] (fun p => Real.log (b.lapse p))) (u,0)| ≤ Cw*V*|u|^(((i:ℝ)+1)*w) ∧
        exteriorFluxU m.domain (Ren227.renormalizedScalarField k B b.scalar m.scalar) (-ε) i (u,V) ≤ Cw*V^2*|u|^(2*((i:ℝ)+1)*w) ∧
        exteriorEnergyV m.domain (Ren227.renormalizedScalarField k B b.scalar m.scalar) (-ε) i (u,V) ≤ Cw*V^2*|u|^(2*((i:ℝ)+1)*w) ∧
        |Cm232.renormalizedForcing {v | (v,V) ∈ m.domain} m.domain m.radius (Ren227.renormalizedScalarField k B b.scalar m.scalar) i (u,V)| ≤
          Cw*V*|u|^(((i:ℝ)+2)*w-1))) ∧
    (∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T,
        |partialV m.domain m.radius (u,V)-(κ/2)*|u|^(w+1)| ≤
          C_PA*|u|^(w+1)*|u|^(2-Elem.b0alpha n) ∧
        |m.radius (u,V)+u/2| ≤ C_PA*|u|^(w+1) ∧
        |u|/4 ≤ m.radius (u,V) ∧ m.radius (u,V) ≤ |u| ∧
        (∀ i ≤ k-1,
          |((partialV m.domain)^[i+1] m.radius) (u,V)| ≤
            C_PA*|u|^(((i:ℝ)+1)*w+1) ∧
          |((partialV m.domain)^[i] m.radius) (u,V)-((partialV B)^[i] b.radius) (u,0)| ≤
            C_PA*V*|u|^(((i:ℝ)+1)*w+1)) ∧
        (C_PA⁻¹*|u|^(w-1) ≤ m.lapse (u,V) ∧
          m.lapse (u,V) ≤ C_PA*|u|^(w-1)) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ k-1 →
          |((partialV m.domain)^[j] (fun p => Real.log (m.lapse p))) (u,V)| ≤
            C_PA*|u|^((j:ℝ)*w)) ∧
        |partialU m.domain m.radius (u,V)+1/2| ≤ C_PA*|u|^w ∧
        (∀ i ≤ k-1,
          |partialU m.domain ((partialV m.domain)^[i] m.radius) (u,V)-
            partialU B ((partialV B)^[i] b.radius) (u,0)| ≤ C_PA*V*|u|^(((i:ℝ)+1)*w)) ∧
        (∀ i ≤ k-1,
          |Cm232.renormalizedForcing {v | (v,V) ∈ m.domain} m.domain m.radius
            (Ren227.renormalizedScalarField k B b.scalar m.scalar) i (u,V)| ≤
              C_PA*V*|u|^(((i:ℝ)+1)*w+δ₁-1))) ∧
    (∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |((partialV m.domain)^[i] m.scalar) (u,V)-((partialV B)^[i] b.scalar) (u,0)| ≤
        Clow*V*|u|^(((i:ℝ)+1)*w)) ∧
    (∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |partialU m.domain ((partialV m.domain)^[i] m.scalar) (u,V)-
        partialU B ((partialV B)^[i] b.scalar) (u,0)| ≤ Cdu*V*|u|^(((i:ℝ)+1)*w-1)) ∧
    (∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T,
      |2*Cm232.mixedV {v | (v,V) ∈ m.domain} m.domain k m.scalar (u,V)+
        partialU m.domain m.radius (u,V)/m.radius (u,V)*((partialV m.domain)^[k] m.scalar) (u,V)| ≤ Ctop*|u|^((k:ℝ)*w-1) ∧
      |((partialV m.domain)^[k] m.scalar) (u,V)| ≤ Ctop*|u|^((k:ℝ)*w)) ∧
    (∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T,
      |((partialV m.domain)^[k] (fun p => Real.log (m.lapse p))) (u,V)| ≤ (2*Clapse)*|u|^((k:ℝ)*w)) ∧
    (∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T,
      |((partialV m.domain)^[k+1] m.radius) (u,V)| ≤ Cr*|u|^(((k:ℝ)+1)*w+1)) := by
  obtain ⟨Cw,Clow,Cdu,Ctop,Clapse,Cr,C_PA,U,Vstar,
    hCw,hlow,hdu,htop,hlapse,hr,hPA,hU,hU1,hV,hV1,h⟩ :=
    ExtOwnerB.mainPropositionAuxiliaryExteriorRegion n k hn hk Λ κ (max C_H 1)
      δ₁ δ₂ hΛ hκ (le_max_right _ _) hδ₁ hδ₁₂ hδ₂
  refine ⟨Cw,Clow,Cdu,Ctop,Clapse,Cr,C_PA,U,Vstar,
    hCw,hlow,hdu,htop,hlapse,hr,hPA,hU,hU1,hV,hV1,?_⟩
  intro uIn ε T S hε hεin huIn hT hTV hS b
  let b' : ExteriorCharacteristicData n k Λ κ (max C_H 1) uIn ε S := {
    lapse := b.lapse
    radius := b.radius
    scalar := b.scalar
    solution := b.solution
    scalarJets := by
      intro u hu j hj hjk
      exact upperBound_max_one (by positivity) (b.scalarJets u hu j hj hjk)
    scalarMixedJets := by
      intro u hu j hj
      exact upperBound_max_one (by positivity) (b.scalarMixedJets u hu j hj)
    radiusValue := by
      intro u hu
      exact upperBound_max_one (by positivity) (b.radiusValue u hu)
    radiusU := by
      intro u hu
      exact upperBound_max_one (by positivity) (b.radiusU u hu)
    radiusV := by
      intro u hu
      have hh := b.radiusV u hu
      rw [mul_assoc] at hh ⊢
      exact upperBound_max_one (by positivity) hh
    radiusJets := by
      intro u hu j hj
      exact upperBound_max_one (by positivity) (b.radiusJets u hu j hj)
    radiusMixedJets := by
      intro u hu j hj
      exact upperBound_max_one (by positivity) (b.radiusMixedJets u hu j hj)
    lapseValue := by
      intro u hu
      exact ⟨lowerBound_max_one hCH (by positivity) (b.lapseValue u hu).1,
        upperBound_max_one (by positivity) (b.lapseValue u hu).2⟩
    logLapseJets := by
      intro u hu j hj hjk
      exact upperBound_max_one (by positivity) (b.logLapseJets u hu j hj hjk) }
  exact h uIn ε T S hε hεin huIn hT hTV hS b'

end CriticalCollapse.SealP52
