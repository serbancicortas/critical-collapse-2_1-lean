module

public import CriticalCollapse.Proofs.ExtOwnerB.StrongWeights
public import CriticalCollapse.Proofs.ExtOwnerA.ImproveLapse

@[expose] public section
namespace CriticalCollapse.ExtOwnerB
open Set P5a288

/-- Graph node P5IMP-W (P51-P52-IMPROVE section 3): instantiate the
actual P5IMP-A2 improvement and derive the endpoint radius weight. The
only open input is the complete bootstrap-closure conclusion, including
all original and endpoint estimates. Constants precede both deltas. -/
theorem p5impW_of_bootstrap (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k)
    (Λ κ C_H Cw : ℝ) (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H) :
    ∃ C₃ M U : ℝ, 0 < C₃ ∧ 0 < M ∧ 0 < U ∧ U ≤ 1/2 ∧
    ∀ (uIn ε T S δ₁ δ₂ : ℝ), 0 < ε → ε < -uIn → |uIn| ≤ U →
    0 < T → T ≤ 1 → 0 < S → 1 < δ₁ → δ₁ < δ₂ → δ₂ < Elem.b0c n^2+1 →
    ∀ b : ExteriorCharacteristicData n k Λ κ C_H uIn ε S,
    ∀ y : ℝ → ℝ, ContDiffOn ℝ (k+1:ℕ) y (Icc 0 T) →
    y 0 = b.radius (-ε,0) →
    derivWithin y (Icc 0 T) 0 = Data223.backgroundJet S ε b.radius 1 →
    ∀ m : Data223.AuxiliaryDevelopment k Λ uIn ε T S b.lapse b.radius b.scalar y,
    let B := Icc uIn (-ε) ×ˢ Icc (-S) 0
    let R := Icc uIn (-ε) ×ˢ Icc 0 T
    let w := Elem.b0c n^2+1
    let ψ := Ren227.renormalizedScalarField k B b.scalar m.scalar
    (hBootstrapClosure : R ⊆ m.domain ∧
      (∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
        |((partialV m.domain)^[i+1] m.radius) (u,V)-((partialV B)^[i+1] b.radius) (u,0)| ≤ V*|u|^(((i:ℝ)+1)*w+1+δ₁) ∧
        |((partialV m.domain)^[i] (fun p => Real.log (m.lapse p))) (u,V)-
          ((partialV B)^[i] (fun p => Real.log (b.lapse p))) (u,0)| ≤ V*|u|^((i:ℝ)*w+δ₂) ∧
        exteriorFluxU m.domain ψ (-ε) i (u,V) ≤ V^2*|u|^(2*((i:ℝ)+1)*w) ∧
        exteriorEnergyV m.domain ψ (-ε) i (u,V) ≤ V^2*|u|^(2*((i:ℝ)+1)*w)) ∧
      (∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
        |((partialV m.domain)^[i+1] m.radius) (u,V)-((partialV B)^[i+1] b.radius) (u,0)| ≤ Cw*V*|u|^(((i:ℝ)+2)*w+1) ∧
        |((partialV m.domain)^[i] (fun p => Real.log (m.lapse p))) (u,V)-
          ((partialV B)^[i] (fun p => Real.log (b.lapse p))) (u,0)| ≤ Cw*V*|u|^(((i:ℝ)+1)*w) ∧
        exteriorFluxU m.domain ψ (-ε) i (u,V) ≤ Cw*V^2*|u|^(2*((i:ℝ)+1)*w) ∧
        exteriorEnergyV m.domain ψ (-ε) i (u,V) ≤ Cw*V^2*|u|^(2*((i:ℝ)+1)*w) ∧
        |Cm232.renormalizedForcing {v | (v,V) ∈ m.domain} m.domain m.radius ψ i (u,V)| ≤
          Cw*V*|u|^(((i:ℝ)+2)*w-1))) →
    ∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |((partialV m.domain)^[i] (fun p => Real.log (m.lapse p))) (u,V)-
        ((partialV B)^[i] (fun p => Real.log (b.lapse p))) (u,0)| ≤ C₃*V*|u|^(((i:ℝ)+1)*w) ∧
      |((partialV m.domain)^[i+1] m.radius) (u,V)-((partialV B)^[i+1] b.radius) (u,0)| ≤
        M*V*|u|^(((i:ℝ)+2)*w+1) := by
  obtain ⟨C₃,U₂,hC₃,hU₂,hU₂1,hI2⟩ := ExtOwnerA.p5impA2 n k hn hk Λ κ C_H hΛ hκ hCH
  obtain ⟨M,U₁,hM,hU₁,hU₁1,hW⟩ := p5impW_of_inputs n k hn hk Λ κ C_H C₃ Cw hΛ hκ hCH hC₃.le
  refine ⟨C₃,M,min U₁ U₂,hC₃,hM,lt_min hU₁ hU₂,(min_le_left _ _).trans hU₁1,?_⟩
  intro uIn ε T S δ₁ δ₂ hε hεin huIn hT hT1 hS hδ₁ hδ₁₂ hδ₂ b y hy hy0 hy1 m
  dsimp only
  intro hClosure
  have hab : uIn < -ε := by linarith
  have hI := hI2 uIn ε T S hε hεin (huIn.trans (min_le_right _ _)) hT hT1 hS b y hy hy0 hy1 m
    δ₁ δ₂ hδ₁ hδ₁₂ hδ₂ uIn ⟨le_rfl,hab.le⟩ T ⟨hT.le,le_rfl⟩ hClosure.1 hClosure.2.1
  exact hW uIn ε T S δ₁ δ₂ hε hεin (huIn.trans (min_le_left _ _)) hT hT1 hS
    hδ₁ hδ₁₂ hδ₂ b y hy hy0 hy1 m hClosure hI

end CriticalCollapse.ExtOwnerB
