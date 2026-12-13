module

public import CriticalCollapse.Proofs.ExtOwnerD.GeneralContinuation
public import CriticalCollapse.Proofs.ExtOwnerD.GeneralPointwise

@[expose] public section
namespace CriticalCollapse.ExtOwnerD
open Set Geom LocRi191 P5a288

/-- Graph node P52P:
for the source general characteristic data, the maximal backward
solution fills the full rectangle and satisfies E, A, all P1–P5, BS3
and N. The coefficient and cutoff depend only on the fixed source
parameters and precede every endpoint, width, datum and solution.
All analytic improvements, continuation, top estimates and quotient
continuity are supplied internally. -/
theorem p52p (k : ℕ) (Λ β δ₁ δ₂ C_H C_L : ℝ)
    (hk : 2 ≤ k) (hΛ : Λ < 0) (hβ : 1 ≤ β) (hδ₁ : 0 < δ₁) (hδ₁₂ : δ₁ < δ₂)
    (hδ₂ : δ₂ < β) (hCH : 1 ≤ C_H) (hCL : 1 ≤ C_L) :
    ∃ C_P U : ℝ, 0 < C_P ∧ 0 < U ∧ U ≤ 1 ∧
    ∀ (a b T : ℝ) (Ωd rd φd : ℝ × ℝ → ℝ),
    a < b → b < 0 → |a| ≤ U → 0 < T → T ≤ 1 →
    ∀ m : BackwardDevelopment k Λ (kR a b 0 T) (dataR a b 0 T) ∅ (fun _ => 0) Ωd rd φd,
    IsMaximalBackwardDevelopment m →
    let D := m.domain
    let Ω := m.lapse
    let r := m.radius
    let φ := m.scalar
    let c := fun j u => ((partialV D)^[j] φ) (u,0)
    let ψ := fun p => φ p-Ren227.taylorVPart k c 0 p
    (∀ u ∈ Icc a b,
      |partialU D φ (u,0)| ≤ C_H*|u|⁻¹ ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV D)^[j] φ) (u,0)| ≤ C_H*|u|^((j:ℝ)*β)) ∧
      (C_H⁻¹*|u| ≤ r (u,0) ∧ r (u,0) ≤ C_H*|u|) ∧
      (C_H⁻¹ ≤ -partialU D r (u,0) ∧ -partialU D r (u,0) ≤ C_H) ∧
      (C_H⁻¹*|u|^(β+1) ≤ partialV D r (u,0) ∧ partialV D r (u,0) ≤ C_H*|u|^(β+1)) ∧
      (∀ i : ℕ, 2 ≤ i → i ≤ k+1 → |((partialV D)^[i] r) (u,0)| ≤ C_H*|u|^((i:ℝ)*β+1)) ∧
      (C_H⁻¹*|u|^(β-1) ≤ Ω (u,0) ∧ Ω (u,0) ≤ C_H*|u|^(β-1)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV D)^[j] (fun p => Real.log (Ω p))) (u,0)| ≤ C_H*|u|^((j:ℝ)*β))) →
    (∀ V ∈ Icc 0 T, ∀ j : ℕ, 1 ≤ j → j ≤ k →
      |((partialV D)^[j] ψ) (b,V)| ≤ C_L*V^(k+1-j)*|b|^(((k:ℝ)+1)*β)) →
    (∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |((partialV D)^[i] (fun p => Real.log (Ω p))) (b,V)-
        ((partialV D)^[i] (fun p => Real.log (Ω p))) (b,0)| ≤ C_L*V*|b|^(((i:ℝ)+1)*β)) →
    (∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |((partialV D)^[i+1] r) (b,V)-((partialV D)^[i+1] r) (b,0)| ≤
        C_L*V*|b|^(((i:ℝ)+2)*β+1)) →
    (∀ V ∈ Icc 0 T, |((partialV D)^[k] (fun p => Real.log (Ω p))) (b,V)| ≤ C_L*|b|^((k:ℝ)*β)) →
    (IsMaximalBackwardDevelopment m ∧ D=kR a b 0 T ∧
        IsDoubleNullSolution k Λ (kR a b 0 T) Ω r φ ∧
        ∀ p ∈ kR a b 0 T, 0 < Ω p) ∧
      (∀ p ∈ D, ∀ i ≤ k-1,
        |((partialV D)^[i+1] r) p-((partialV D)^[i+1] r) (p.1,0)| ≤
          (1/2)*p.2*|p.1|^(((i:ℝ)+1)*β+1+δ₁) ∧
        |((partialV D)^[i] (fun p => Real.log (Ω p))) p-((partialV D)^[i] (fun p => Real.log (Ω p))) (p.1,0)| ≤
          (1/2)*p.2*|p.1|^((i:ℝ)*β+δ₂) ∧
        P5a288.exteriorFluxU D ψ b i p ≤ (1/2)*p.2^2*|p.1|^(2*((i:ℝ)+1)*β) ∧
        P5a288.exteriorEnergyV D ψ b i p ≤ (1/2)*p.2^2*|p.1|^(2*((i:ℝ)+1)*β)) ∧
      (∀ p ∈ D,
        ((2*C_H)⁻¹*|p.1|^(β+1) ≤ partialV D r p ∧
          partialV D r p ≤ 2*C_H*|p.1|^(β+1)) ∧
        ((2*C_H)⁻¹*|p.1| ≤ r p ∧ r p ≤ 2*C_H*|p.1|) ∧
        ((2*C_H)⁻¹ ≤ -partialU D r p ∧ -partialU D r p ≤ 2*C_H) ∧
        (∀ m : ℕ, 1 ≤ m → m ≤ k+1 → |((partialV D)^[m] r) p| ≤ C_P*|p.1|^((m:ℝ)*β+1)) ∧
        (∀ i ≤ k-1, |((partialV D)^[i] r) p-((partialV D)^[i] r) (p.1,0)| ≤
          C_P*p.2*|p.1|^(((i:ℝ)+1)*β+1)) ∧
        ((2*C_H)⁻¹*|p.1|^(β-1) ≤ Ω p ∧ Ω p ≤ 2*C_H*|p.1|^(β-1)) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV D)^[j] (fun p => Real.log (Ω p))) p| ≤ C_P*|p.1|^((j:ℝ)*β)) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV D)^[j] φ) p| ≤ C_P*|p.1|^((j:ℝ)*β)) ∧
        |partialU D φ p| ≤ C_P*|p.1|⁻¹ ∧
        (∀ i ≤ k-1, |partialU D ((partialV D)^[i] φ) p-
            partialU D ((partialV D)^[i] φ) (p.1,0)| ≤ C_P*p.2*|p.1|^(((i:ℝ)+1)*β-1)) ∧
        (∀ i ≤ k-1, |partialU D ((partialV D)^[i] r) p-
            partialU D ((partialV D)^[i] r) (p.1,0)| ≤ C_P*p.2*|p.1|^(((i:ℝ)+1)*β))) ∧
      (∀ G : Set (ℝ × ℝ), IsBPast (kR a b 0 T) G → G ⊆ D →
        (∀ p ∈ G, ∀ i ≤ k-1,
          |((partialV D)^[i+1] r) p-((partialV D)^[i+1] r) (p.1,0)| ≤
            p.2*|p.1|^(((i:ℝ)+1)*β+1+δ₁) ∧
          |((partialV D)^[i] (fun p => Real.log (Ω p))) p-((partialV D)^[i] (fun p => Real.log (Ω p))) (p.1,0)| ≤
            p.2*|p.1|^((i:ℝ)*β+δ₂) ∧
          P5a288.exteriorFluxU D ψ b i p ≤ p.2^2*|p.1|^(2*((i:ℝ)+1)*β) ∧
          P5a288.exteriorEnergyV D ψ b i p ≤ p.2^2*|p.1|^(2*((i:ℝ)+1)*β)) →
        ∀ p ∈ G, (2*C_H)⁻¹*|b| ≤ r p ∧
          (2*C_H)⁻¹*|b|^(β+1) ≤ partialV D r p ∧ Ω p ≤ 2*C_H) ∧
      (∀ i ≤ k-1,
        ContinuousOn (P5a288.exteriorQ1 D D r r β δ₁ i) D ∧
        ContinuousOn (P5a288.exteriorQ2 D D Ω Ω β δ₂ i) D ∧
        ContinuousOn (P5a288.exteriorQ3 D ψ b β i) D ∧
        ContinuousOn (P5a288.exteriorQ4 D ψ b β i) D) ∧
      (∀ p ∈ D, ∃ C : ℝ, 0 < C ∧
        ∀ q ∈ Icc p.1 b ×ˢ Icc 0 p.2, |((partialV D)^[k] ψ) q| ≤ C*q.2) := by
  obtain ⟨CP,Up,hCP,hUp,hUp1,hpoint⟩ := generalized_pointwise_estimates k Λ β δ₁ δ₂ C_H C_L
    hk hβ hδ₁ hδ₁₂ hδ₂ hCH hCL
  obtain ⟨Uc,hUc,hUc1,hcont⟩ := generalized_bootstrap_continuation k Λ β δ₁ δ₂ C_H C_L
    hk hΛ hβ hδ₁ hδ₁₂ hδ₂ hCH hCL
  refine ⟨CP,min Up Uc,hCP,lt_min hUp hUc,(min_le_left _ _).trans hUp1,?_⟩
  intro a b T Ωd rd φd hab hb haU hT hT1 m hmax
  dsimp only
  intro hB hL1 hL2 hL3 hL5
  obtain ⟨hfull,hs,hA,hBS3,hN,hlocal⟩ := hcont a b T Ωd rd φd hab hb
    (haU.trans (min_le_right _ _)) hT hT1 m hmax hB hL1 hL2 hL3
  have hD : m.domain=Icc a b ×ˢ Icc 0 T := hfull
  have hweak : ∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |((partialV m.domain)^[i+1] m.radius) (u,V)-((partialV m.domain)^[i+1] m.radius) (u,0)| ≤ V*|u|^(((i:ℝ)+1)*β+1+δ₁) ∧
      |((partialV m.domain)^[i] (fun p => Real.log (m.lapse p))) (u,V)-
        ((partialV m.domain)^[i] (fun p => Real.log (m.lapse p))) (u,0)| ≤ V*|u|^((i:ℝ)*β+δ₂) ∧
      exteriorFluxU m.domain (fun p => m.scalar p-Ren227.taylorVPart k
        (fun j u => ((partialV m.domain)^[j] m.scalar) (u,0)) 0 p) b i (u,V) ≤ V^2*|u|^(2*((i:ℝ)+1)*β) ∧
      exteriorEnergyV m.domain (fun p => m.scalar p-Ren227.taylorVPart k
        (fun j u => ((partialV m.domain)^[j] m.scalar) (u,0)) 0 p) b i (u,V) ≤ V^2*|u|^(2*((i:ℝ)+1)*β) := by
    intro u hu V hV i hi
    obtain ⟨h1,h2,h3,h4⟩ := hA u hu V hV i hi
    have hV0 := hV.1
    refine ⟨h1.trans ?_,h2.trans ?_,h3.trans ?_,h4.trans ?_⟩ <;>
      nlinarith only [Real.rpow_nonneg (abs_nonneg u) (((i:ℝ)+1)*β+1+δ₁),
        Real.rpow_nonneg (abs_nonneg u) ((i:ℝ)*β+δ₂),
        Real.rpow_nonneg (abs_nonneg u) (2*((i:ℝ)+1)*β),
        mul_nonneg hV0 (Real.rpow_nonneg (abs_nonneg u) (((i:ℝ)+1)*β+1+δ₁)),
        mul_nonneg hV0 (Real.rpow_nonneg (abs_nonneg u) ((i:ℝ)*β+δ₂)),
        mul_nonneg (sq_nonneg V) (Real.rpow_nonneg (abs_nonneg u) (2*((i:ℝ)+1)*β))]
  have hpointwise := hpoint a b T m.lapse m.radius m.scalar hab hb (haU.trans (min_le_left _ _)) hT hT1 hs
    (by simpa only [hD] using hB) (by simpa only [hD] using hL1) (by simpa only [hD] using hL5)
    (by simpa only [hD] using hweak)
  refine ⟨⟨hmax,hfull,hs,fun p hp => hs.2.2.2.2.2.1 p hp⟩,?_,?_,?_,hN,hlocal⟩
  · intro p hp i hi
    exact hA p.1 (m.sub hp).1 p.2 (m.sub hp).2 i hi
  · intro p hp
    have hh := hpointwise p.1 (m.sub hp).1 p.2 (m.sub hp).2
    simpa only [hD] using hh
  · intro G _hG hGD _hboot p hp
    exact hBS3 p (hGD hp)

end CriticalCollapse.ExtOwnerD
