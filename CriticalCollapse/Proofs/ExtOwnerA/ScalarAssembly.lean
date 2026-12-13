module

public import CriticalCollapse.Proofs.ExtOwnerA.DuExport
public import CriticalCollapse.Proofs.ExtOwnerA.TopDevelopment

@[expose] public section
namespace CriticalCollapse.ExtOwnerA
open Set P5a288

/-- Graph nodes P:main-proposition-auxiliary-exterior-region#pointwise-dv-phi-low,
#pointwise-du-phi and #pointwise-dvk-phi (source L2131–2150):
all scalar estimates on the actual auxiliary development from H3/H4/H9,
preliminary P2/P4 and full-rectangle A4, with one common coefficient.
Every scalar predecessor is discharged internally. -/
theorem scalar_estimates_of_a4
    (n k : ℕ) (C_H C_PA C₄ : ℝ)
    (hCH : 0 ≤ C_H) (hPA : 0 ≤ C_PA) (hC₄ : 0 ≤ C₄) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (Λ uIn ε T S : ℝ) (Ω2 r φ : ℝ × ℝ → ℝ) (y : ℝ → ℝ),
    0 < ε → ε < -uIn → |uIn| ≤ 1 → 0 < T → T ≤ 1 → 0 < S →
    let B := Icc uIn (-ε) ×ˢ Icc (-S) 0
    let w := Elem.b0c n^2+1
    IsDoubleNullSolution k Λ B Ω2 r φ →
    (∀ u ∈ Icc uIn (-ε), ∀ j : ℕ, 1 ≤ j → j ≤ k →
      |((partialV B)^[j] φ) (u,0)| ≤ C_H*|u|^((j:ℝ)*w)) →
    (∀ u ∈ Icc uIn (-ε), ∀ j ≤ k-1,
      |partialU B ((partialV B)^[j] φ) (u,0)| ≤ C_H*|u|^((j:ℝ)*w-1)) →
    (∀ u ∈ Icc uIn (-ε), ∀ j ≤ k-1,
      |partialU B ((partialV B)^[j] r) (u,0)| ≤ C_H*|u|^((j:ℝ)*w)) →
    ContDiffOn ℝ (k+1:ℕ) y (Icc 0 T) → y 0 = r (-ε,0) →
    derivWithin y (Icc 0 T) 0 = Data223.backgroundJet S ε r 1 →
    ∀ m : Data223.AuxiliaryDevelopment k Λ uIn ε T S Ω2 r φ y,
    Icc uIn (-ε) ×ˢ Icc 0 T ⊆ m.domain →
    (∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T,
      |u|/4 ≤ m.radius (u,V) ∧ m.radius (u,V) ≤ |u| ∧
      (∀ i ≤ k-1,
        |((partialV m.domain)^[i+1] m.radius) (u,V)| ≤ C_PA*|u|^(((i:ℝ)+1)*w+1) ∧
        |((partialV m.domain)^[i] m.radius) (u,V)-((partialV B)^[i] r) (u,0)| ≤
          C_PA*V*|u|^(((i:ℝ)+1)*w+1))) →
    (∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T,
      |partialU m.domain m.radius (u,V)+1/2| ≤ C_PA*|u|^w ∧
      (∀ i ≤ k-1,
        |partialU m.domain ((partialV m.domain)^[i] m.radius) (u,V)-
          partialU B ((partialV B)^[i] r) (u,0)| ≤ C_PA*V*|u|^(((i:ℝ)+1)*w))) →
    (∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      exteriorEnergyV m.domain (Ren227.renormalizedScalarField k B φ m.scalar)
        (-ε) i (u,V) ≤ C₄*V^2*|u|^(2*((i:ℝ)+1)*w)) →
    ∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T,
      (∀ i ≤ k-1,
        |((partialV m.domain)^[i] m.scalar) (u,V)-((partialV B)^[i] φ) (u,0)| ≤
          C*V*|u|^(((i:ℝ)+1)*w) ∧
        |partialU m.domain ((partialV m.domain)^[i] m.scalar) (u,V)-
          partialU B ((partialV B)^[i] φ) (u,0)| ≤ C*V*|u|^(((i:ℝ)+1)*w-1)) ∧
      |2*Cm232.mixedV (Icc uIn (-ε)) m.domain k m.scalar (u,V)+
        partialU m.domain m.radius (u,V)/m.radius (u,V)*
          ((partialV m.domain)^[k] m.scalar) (u,V)| ≤ C*|u|^((k:ℝ)*w-1) ∧
      |((partialV m.domain)^[k] m.scalar) (u,V)| ≤ C*|u|^((k:ℝ)*w) := by
  obtain ⟨Cl,hCl,hl⟩ := mainPropositionAuxiliaryExteriorRegion_pointwiseDvPhiLow n k C_H C₄ hCH hC₄
  obtain ⟨Cd,hCd,hd⟩ := mainPropositionAuxiliaryExteriorRegion_pointwiseDuPhi n k C_H C_PA C₄ hCH hPA hC₄
  obtain ⟨Ct,hCt,ht⟩ := mainPropositionAuxiliaryExteriorRegion_pointwiseDvkPhi n k C_H C_PA Cl Cd
    hCH hPA hCl.le hCd.le
  refine ⟨Cl+Cd+Ct,by positivity,?_⟩
  intro Λ uIn ε T S Ω2 r φ y hε hεin huIn hT hT1 hS
  dsimp only
  intro hs h3 h4 h9 hy hy0 hy1 m hfull h2 h4r hA4
  have hLow := hl Λ uIn ε T S Ω2 r φ y hε hεin huIn hT hT1 hS hs h3 hy hy0 hy1 m hfull hA4
  have hDu := hd Λ uIn ε T S Ω2 r φ y hε hεin huIn hT hT1 hS hs h3 h4 h9 hy hy0 hy1
    m hfull h2 h4r hA4
  have hTop := ht Λ uIn ε T S Ω2 r φ y hε hεin huIn hT hT1 hS hs h3 h4 h9 hy hy0 hy1
    m hfull h2 h4r hLow hDu
  intro u hu V hV
  refine ⟨?_,?_,?_⟩
  · intro i hi
    constructor
    · exact (hLow u hu V hV i hi).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith : Cl ≤ Cl+Cd+Ct) hV.1) (by positivity))
    · exact (hDu u hu V hV i hi).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith : Cd ≤ Cl+Cd+Ct) hV.1) (by positivity))
  · exact (hTop u hu V hV).1.trans (mul_le_mul_of_nonneg_right (by linarith : Ct ≤ Cl+Cd+Ct) (by positivity))
  · exact (hTop u hu V hV).2.trans (mul_le_mul_of_nonneg_right (by linarith : Ct ≤ Cl+Cd+Ct) (by positivity))

end CriticalCollapse.ExtOwnerA
