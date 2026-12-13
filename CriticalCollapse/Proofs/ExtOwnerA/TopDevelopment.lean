module

public import CriticalCollapse.Proofs.ExtOwnerA.TopExport
public import CriticalCollapse.Proofs.P5a288.Low

@[expose] public section
namespace CriticalCollapse.ExtOwnerA
open Set

/-- Graph node P:main-proposition-auxiliary-exterior-region#pointwise-dvk-phi
(source L2145–2150): both P17 and the top scalar bound on the actual
auxiliary development, under the source preliminary P2/P4 and the full
low and mixed scalar conclusions. All coefficients and the outgoing top
Taylor trace are derived internally. -/
theorem mainPropositionAuxiliaryExteriorRegion_pointwiseDvkPhi
    (n k : ℕ) (C_H C_PA Clow Cdu : ℝ)
    (hCH : 0 ≤ C_H) (hPA : 0 ≤ C_PA) (hlow : 0 ≤ Clow) (hdu : 0 ≤ Cdu) :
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
    (hPointwiseDvPhiLow : ∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |((partialV m.domain)^[i] m.scalar) (u,V)-((partialV B)^[i] φ) (u,0)| ≤
        Clow*V*|u|^(((i:ℝ)+1)*w)) →
    (hPointwiseDuPhi : ∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |partialU m.domain ((partialV m.domain)^[i] m.scalar) (u,V)-
        partialU B ((partialV B)^[i] φ) (u,0)| ≤ Cdu*V*|u|^(((i:ℝ)+1)*w-1)) →
    ∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T,
      |2*Cm232.mixedV (Icc uIn (-ε)) m.domain k m.scalar (u,V)+
        partialU m.domain m.radius (u,V)/m.radius (u,V)*
          ((partialV m.domain)^[k] m.scalar) (u,V)| ≤ C*|u|^((k:ℝ)*w-1) ∧
      |((partialV m.domain)^[k] m.scalar) (u,V)| ≤ C*|u|^((k:ℝ)*w) := by
  obtain ⟨C,hC,hbound⟩ := mainPropositionAuxiliaryExteriorRegion_pointwiseDvkPhi_of_inputs
    n k C_H C_PA Clow Cdu hCH hPA hlow hdu
  refine ⟨C,hC,?_⟩
  intro Λ uIn ε T S Ω2 r φ y hε hεin huIn hT hT1 hS
  dsimp only
  intro hs h3 h4 h9 _hy hy0 _hy1 m hfull h2 h4r hLow hDu
  let B := Icc uIn (-ε) ×ˢ Icc (-S) 0
  let D := Icc uIn (-ε) ×ˢ Icc 0 T
  have hab : uIn < -ε := by linarith
  have hD : m.domain = D := subset_antisymm m.sub hfull
  have hsa : IsDoubleNullSolution k Λ D m.lapse m.radius m.scalar := by rw [← hD]; exact m.solution
  have hedge : ∀ V ∈ Icc 0 T, m.scalar (-ε,V) =
      Ode.taylorPoly k (fun j => ((partialV B)^[j] φ) (-ε,0)) V := by
    intro V hV
    rw [((Bt233.development_traces hs hS hy0 m).2 V hV).1]
    unfold Ode.taylorPoly
    apply Finset.sum_congr rfl
    intro j hj
    rw [Data223.backgroundJet_eq_partialV hab hS hs.2.1 hs.2.2.2.2.1
      (show j ≤ k by have := Finset.mem_range.mp hj; omega)]
  rw [hD] at h2 h4r hLow hDu ⊢
  exact hbound uIn ε T Λ B r φ m.lapse m.radius m.scalar hε hab huIn hT hT1
    hsa h3 h4 h9 hedge h2 h4r hLow hDu

end CriticalCollapse.ExtOwnerA
