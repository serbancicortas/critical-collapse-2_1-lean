module

public import CriticalCollapse.Proofs.ExtOwnerB.StrongWeightsComplete
public import CriticalCollapse.Proofs.ExtOwnerA.CompleteCanonical

@[expose] public section
namespace CriticalCollapse.ExtOwnerB
open Set P5a288

/-- Graph node P5IMP-W (P51-P52-IMPROVE section 3): both endpoint
weights for the maximal auxiliary development, with the landed closure
and lapse improvement instantiated internally. -/
theorem p5impW (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k)
    (Λ κ C_H : ℝ) (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H) :
    ∃ C₃ M U Vstar : ℝ, 0 < C₃ ∧ 0 < M ∧ 0 < U ∧ U ≤ 1/2 ∧
    0 < Vstar ∧ Vstar ≤ 1 ∧
    ∀ (uIn ε T S : ℝ), 0 < ε → ε < -uIn → |uIn| ≤ U →
    0 < T → T ≤ Vstar → 0 < S →
    ∀ b : ExteriorCharacteristicData n k Λ κ C_H uIn ε S,
    ∀ y : ℝ → ℝ, ContDiffOn ℝ (k+1:ℕ) y (Icc 0 T) →
    y 0 = b.radius (-ε,0) →
    derivWithin y (Icc 0 T) 0 = Data223.backgroundJet S ε b.radius 1 →
    ∀ m : Data223.AuxiliaryDevelopment k Λ uIn ε T S b.lapse b.radius b.scalar y,
    LocRi191.IsMaximalBackwardDevelopment m →
    let B := Icc uIn (-ε) ×ˢ Icc (-S) 0
    let w := Elem.b0c n^2+1
    ∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |((partialV m.domain)^[i] (fun p => Real.log (m.lapse p))) (u,V)-
        ((partialV B)^[i] (fun p => Real.log (b.lapse p))) (u,0)| ≤ C₃*V*|u|^(((i:ℝ)+1)*w) ∧
      |((partialV m.domain)^[i+1] m.radius) (u,V)-((partialV B)^[i+1] b.radius) (u,0)| ≤
        M*V*|u|^(((i:ℝ)+2)*w+1) := by
  obtain ⟨Cw,_hCw,Uc,Vstar,hUc,hUc1,hV,hV1,hclosure⟩ :=
    ExtOwnerA.mainPropositionAuxiliaryExteriorRegion_bootstrapClosure_canonical
      n k hn hk Λ κ C_H hΛ hκ hCH
  obtain ⟨C₃,M,Uw,hC₃,hM,hUw,hUw1,hW⟩ :=
    p5impW_of_bootstrap n k hn hk Λ κ C_H Cw hΛ hκ hCH
  refine ⟨C₃,M,min Uc Uw,Vstar,hC₃,hM,lt_min hUc hUw,
    (min_le_left _ _).trans hUc1,hV,hV1,?_⟩
  intro uIn ε T S hε hεin huIn hT hTV hS b y hy hy0 hy1 m hmax
  dsimp only
  obtain ⟨hδ₁,hδ₁₂,hδ₂⟩ := Bt233.bootstrap_exponents n hn
  exact hW uIn ε T S _ _ hε hεin (huIn.trans (min_le_right _ _)) hT
    (hTV.trans hV1) hS hδ₁ hδ₁₂ hδ₂ b y hy hy0 hy1 m
    (hclosure uIn ε T S hε hεin (huIn.trans (min_le_left _ _)) hT hTV hS
      b y hy hy0 hy1 m hmax)

end CriticalCollapse.ExtOwnerB
