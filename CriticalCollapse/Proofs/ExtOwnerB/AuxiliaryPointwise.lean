module

public import CriticalCollapse.Proofs.ExtOwnerB.DevelopedTop
public import CriticalCollapse.Proofs.ExtOwnerB.StrongWeightsComplete
public import CriticalCollapse.Proofs.ExtOwnerA.CompleteCanonical

@[expose] public section
namespace CriticalCollapse.ExtOwnerB
open Set P5a288

/-- Graph nodes P52G-TL, P52G-TR and pointwise-dvk-lapse/r
(source L2131–2161): instantiate the landed closure on the actual maximal
auxiliary development. Canonical bootstrap exponents are fixed internally;
there is no open closure premise. All coefficients precede every datum. -/
theorem auxiliary_pointwise (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k)
    (Λ κ C_H : ℝ) (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H) :
    ∃ Clow Cdu Ctop Clapse Cr U Vstar : ℝ,
      0 < Clow ∧ 0 < Cdu ∧ 0 < Ctop ∧ 0 < Clapse ∧ 0 < Cr ∧
      0 < U ∧ U ≤ 1/2 ∧ 0 < Vstar ∧ Vstar ≤ 1 ∧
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
    (∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |((partialV m.domain)^[i] m.scalar) (u,V)-((partialV B)^[i] b.scalar) (u,0)| ≤
        Clow*V*|u|^(((i:ℝ)+1)*w)) ∧
    (∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |partialU m.domain ((partialV m.domain)^[i] m.scalar) (u,V)-
        partialU B ((partialV B)^[i] b.scalar) (u,0)| ≤ Cdu*V*|u|^(((i:ℝ)+1)*w-1)) ∧
    (∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T,
      |2*Cm232.mixedV (Icc uIn (-ε)) m.domain k m.scalar (u,V)+
        partialU m.domain m.radius (u,V)/m.radius (u,V)*((partialV m.domain)^[k] m.scalar) (u,V)| ≤
          Ctop*|u|^((k:ℝ)*w-1) ∧
      |((partialV m.domain)^[k] m.scalar) (u,V)| ≤ Ctop*|u|^((k:ℝ)*w)) ∧
    (∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T,
      |((partialV m.domain)^[k] (fun p => Real.log (m.lapse p))) (u,V)| ≤ Clapse*|u|^((k:ℝ)*w) ∧
      |((partialV m.domain)^[k] (fun p => Real.log (m.lapse p))) (u,V)| ≤ Clapse*(ε^((k:ℝ)*w)+|u|^((k:ℝ)*w)) ∧
      Clapse*(ε^((k:ℝ)*w)+|u|^((k:ℝ)*w)) ≤ (2*Clapse)*|u|^((k:ℝ)*w) ∧
      |((partialV m.domain)^[k] (fun p => Real.log (m.lapse p))) (u,V)| ≤ (2*Clapse)*|u|^((k:ℝ)*w)) ∧
    (∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T,
      |((partialV m.domain)^[k+1] m.radius) (u,V)| ≤ Cr*|u|^(((k:ℝ)+1)*w+1)) := by
  obtain ⟨Cw,hCw,Uc,Vstar,hUc,hUc1,hV,hV1,hclosure⟩ :=
    ExtOwnerA.mainPropositionAuxiliaryExteriorRegion_bootstrapClosure_canonical
      n k hn hk Λ κ C_H hΛ hκ hCH
  obtain ⟨Clow,Cdu,Ctop,Clapse,Cr,Ut,hlow,hdu,htop,hlapse,hr,hUt,hUt1,hpoint⟩ :=
    auxiliary_pointwise_of_bootstrap n k hn hk Λ κ C_H Cw hΛ hκ hCH
  refine ⟨Clow,Cdu,Ctop,Clapse,Cr,min Uc Ut,Vstar,hlow,hdu,htop,hlapse,hr,
    lt_min hUc hUt,(min_le_left _ _).trans hUc1,hV,hV1,?_⟩
  intro uIn ε T S hε hεin huIn hT hTV hS b y hy hy0 hy1 m hmax
  dsimp only
  obtain ⟨hδ₁,hδ₁₂,hδ₂⟩ := Bt233.bootstrap_exponents n hn
  exact hpoint uIn ε T S _ _ hε hεin (huIn.trans (min_le_right _ _)) hT
    (hTV.trans hV1) hS hδ₁ hδ₁₂ hδ₂ b y hy hy0 hy1 m
    (hclosure uIn ε T S hε hεin (huIn.trans (min_le_left _ _)) hT hTV hS
      b y hy hy0 hy1 m hmax)

end CriticalCollapse.ExtOwnerB
