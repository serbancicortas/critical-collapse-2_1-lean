module

public import CriticalCollapse.Proofs.Fb241.Solutions
public import CriticalCollapse.Proofs.Pa236.Main

@[expose] public section
namespace CriticalCollapse.Fb241
open Set

/-- Graph node P:main-proposition-auxiliary-exterior-region#preliminary-aux-estimates
(source L2062–2072): complete P1–P4 and FB under source A1–A2
on Q, with the exact range 1 < delta_1 < delta_2 < w. Conditional only
on the literal LR1–LR2 predecessor conclusions. Characteristic scalar
bounds are source H3–H4. The scalar identity and the seven-term forcing
estimate are proved inputs, and background positivity away from the cone
is derived on a collar. No residual estimate is assumed. Constants and
threshold precede epsilon, deltas, fields, auxiliary development and Q. -/
theorem mainPropositionAuxiliaryExteriorRegion_preliminaryAuxEstimates_of_lr_inputs
    (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k) (Λ κ C_H : ℝ)
    (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H)
    (C_L : ℝ) (_hCL : 0 ≤ C_L) :
    let w := Elem.b0c n^2+1
    ∃ C_PA U : ℝ, 0 < C_PA ∧ 0 < U ∧ U ≤ 1/2 ∧
      ∀ uIn ε : ℝ, 0 < ε → ε < -uIn → |uIn| ≤ U →
      ∀ T S : ℝ, 0 < T → T ≤ 1 → 0 < S →
      ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      let B := Icc uIn (-ε) ×ˢ Icc (-S) 0
      IsDoubleNullSolution k Λ B Ω2 r φ →
      (∀ u ∈ Icc uIn (-ε), ∀ j : ℕ, 1 ≤ j → j ≤ k →
        |((partialV B)^[j] φ) (u,0)| ≤ C_H*|u|^((j:ℝ)*w)) →
      (∀ u ∈ Icc uIn (-ε), ∀ j ≤ k,
        |Cm232.mixedV (Icc uIn (-ε)) B j φ (u,0)| ≤ C_H*|u|^((j:ℝ)*w-1)) →
      (∀ u ∈ Icc uIn (-ε), |r (u,0)+u/2| ≤ C_H*|u|^(w+1)) →
      (∀ u ∈ Icc uIn (-ε), |partialU B r (u,0)+1/2| ≤ C_H*|u|^w) →
      (∀ u ∈ Icc uIn (-ε),
        |partialV B r (u,0)-(κ/2)*|u|^(w+1)| ≤
          C_H*|u|^(w+1)*|u|^(2-Elem.b0alpha n)) →
      (∀ u ∈ Icc uIn (-ε), ∀ i ≤ k,
        |((partialV B)^[i] r) (u,0)| ≤ C_H*|u|^((i:ℝ)*w+1)) →
      (∀ u ∈ Icc uIn (-ε),
        C_H⁻¹*|u|^(w-1) ≤ Ω2 (u,0) ∧ Ω2 (u,0) ≤ C_H*|u|^(w-1)) →
      (∀ u ∈ Icc uIn (-ε), ∀ j : ℕ, 1 ≤ j → j ≤ k-1 →
        |((partialV B)^[j] (fun p => Real.log (Ω2 p))) (u,0)| ≤
          C_H*|u|^((j:ℝ)*w)) →
      ∀ y : ℝ → ℝ, ContDiffOn ℝ (k+1:ℕ) y (Icc 0 T) →
      y 0 = r (-ε,0) →
      derivWithin y (Icc 0 T) 0 = Data223.backgroundJet S ε r 1 →
      ∀ m : Data223.AuxiliaryDevelopment k Λ uIn ε T S Ω2 r φ y,
      ∀ δ₁ δ₂ : ℝ, 1 < δ₁ → δ₁ < δ₂ → δ₂ < w →
      ∀ a ∈ Icc uIn (-ε), ∀ t ∈ Icc 0 T,
      (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, (u,V) ∈ m.domain) →
      (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
        |((partialV m.domain)^[i+1] m.radius) (u,V) -
          ((partialV B)^[i+1] r) (u,0)| ≤ V*|u|^(((i:ℝ)+1)*w+1+δ₁)) →
      (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
        |((partialV m.domain)^[i] (fun p => Real.log (m.lapse p))) (u,V) -
          ((partialV B)^[i] (fun p => Real.log (Ω2 p))) (u,0)| ≤
            V*|u|^((i:ℝ)*w+δ₂)) →
      (∀ u ∈ Icc a (-ε), ∀ j : ℕ, 1 ≤ j → j ≤ k →
        |((partialV B)^[j] (fun p => Real.log (r p))) (u,0)| ≤ C_L*|u|^((j:ℝ)*w)) →
      (∀ u ∈ Icc a (-ε), ∀ j ≤ k-1,
        |partialU B ((partialV B)^[j] (fun p => Real.log (r p))) (u,0)| ≤
          C_L*|u|^((j:ℝ)*w-1)) →
      (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ j : ℕ, 1 ≤ j → j ≤ k →
        |((partialV m.domain)^[j] (fun p => Real.log (m.radius p))) (u,V)| ≤
          C_L*|u|^((j:ℝ)*w)) →
      (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ j ≤ k-1,
        |partialU m.domain ((partialV m.domain)^[j] (fun p => Real.log (m.radius p))) (u,V)| ≤
          C_L*|u|^((j:ℝ)*w-1)) →
      (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ j : ℕ, 1 ≤ j → j ≤ k →
        |((partialV m.domain)^[j] (fun p => Real.log (m.radius p))) (u,V) -
          ((partialV B)^[j] (fun p => Real.log (r p))) (u,0)| ≤
            C_L*V*|u|^((j:ℝ)*w+δ₁)) →
      (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ l ≤ k-1,
        |partialU m.domain ((partialV m.domain)^[l] (fun p => Real.log (m.radius p))) (u,V) -
          partialU B ((partialV B)^[l] (fun p => Real.log (r p))) (u,0)| ≤
            C_L*V*|u|^((l:ℝ)*w-1+δ₁)) →
      ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t,
        |partialV m.domain m.radius (u,V)-(κ/2)*|u|^(w+1)| ≤
          C_PA*|u|^(w+1)*|u|^(2-Elem.b0alpha n) ∧
        |m.radius (u,V)+u/2| ≤ C_PA*|u|^(w+1) ∧
        |u|/4 ≤ m.radius (u,V) ∧ m.radius (u,V) ≤ |u| ∧
        (∀ i ≤ k-1,
          |((partialV m.domain)^[i+1] m.radius) (u,V)| ≤
            C_PA*|u|^(((i:ℝ)+1)*w+1) ∧
          |((partialV m.domain)^[i] m.radius) (u,V)-((partialV B)^[i] r) (u,0)| ≤
            C_PA*V*|u|^(((i:ℝ)+1)*w+1)) ∧
        (C_PA⁻¹*|u|^(w-1) ≤ m.lapse (u,V) ∧
          m.lapse (u,V) ≤ C_PA*|u|^(w-1)) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ k-1 →
          |((partialV m.domain)^[j] (fun p => Real.log (m.lapse p))) (u,V)| ≤
            C_PA*|u|^((j:ℝ)*w)) ∧
        |partialU m.domain m.radius (u,V)+1/2| ≤ C_PA*|u|^w ∧
        (∀ i ≤ k-1,
          |partialU m.domain ((partialV m.domain)^[i] m.radius) (u,V)-
            partialU B ((partialV B)^[i] r) (u,0)| ≤ C_PA*V*|u|^(((i:ℝ)+1)*w)) ∧
        (∀ i ≤ k-1,
          |Cm232.renormalizedForcing {v | (v,V) ∈ m.domain} m.domain m.radius
            (Ren227.renormalizedScalarField k B φ m.scalar) i (u,V)| ≤
              C_PA*V*|u|^(((i:ℝ)+1)*w+δ₁-1)) := by
  dsimp only
  obtain ⟨A,U,hA,hU,hU1,hpa⟩ := Pa236.p52gPa n k hn hk Λ κ C_H hΛ hκ hCH
  let C₀ := max C_H (max 1 C_L)
  have hC₀ : 1 ≤ C₀ := (le_max_left 1 C_L).trans (le_max_right _ _)
  have hH₀ : C_H ≤ C₀ := le_max_left _ _
  have hL₀ : C_L ≤ C₀ := (le_max_right 1 C_L).trans (le_max_right _ _)
  obtain ⟨B,hB,hfb⟩ := p52gFb_solutions_of_lr_inputs k hk C₀ hC₀
  let C := max A B
  have hAC : A ≤ C := le_max_left _ _
  have hBC : B ≤ C := le_max_right _ _
  have hC : 0 < C := hA.trans_le hAC
  refine ⟨C,U,hC,hU,hU1,?_⟩
  intro uIn ε hε hεin huIn T S hT hT1 hS Ω2 r φ hs h3 h4 h5 h6 h7 h8 h10 h12
    y hy hy0 hy1 m δ₁ δ₂ hδ₁ hδ₁₂ hδ₂ a ha t ht hrect hA1 hA2
    hLV hLU hLVA hLUA hLRV hLRU
  have hδPA : 2-Elem.b0alpha n ≤ δ₁ :=
    (Elem.b0Par_two_sub_alpha n hn).2.2.le.trans hδ₁.le
  have hp := hpa uIn ε hε hεin huIn T S hT hT1 hS Ω2 r φ hs
    h5 h6 h7 h8 h10 h12 y hy hy0 hy1 m δ₁ δ₂ hδPA hδ₁₂ hδ₂
    a ha t ht hrect hA1 hA2
  have hab : uIn < -ε := by linarith
  have hr0 : ∀ u ∈ Icc uIn (-ε), 0 < r (u,0) := by
    intro u hu
    have he := (Bt233.development_traces hs hS hy0 m).1 u hu |>.1
    rw [← he]
    exact m.positive (u,0) (m.contains (Or.inr ⟨hu,rfl⟩)) (by simp)
  intro u hu V hV
  have hV0 : 0 ≤ V := hV.1
  have huB : u ∈ Icc uIn (-ε) := ⟨ha.1.trans hu.1,hu.2⟩
  have hu0 : u < 0 := by linarith [hu.2]
  have huIn0 : uIn < 0 := by linarith
  have hu1 : |u| ≤ 1 := by
    have hi := huIn.trans hU1
    rw [abs_of_neg huIn0] at hi
    rw [abs_of_neg hu0]
    linarith [huB.1]
  have hf (i : ℕ) (hi : i ≤ k-1) :
      |Cm232.renormalizedForcing {v | (v,V) ∈ m.domain} m.domain m.radius
        (Ren227.renormalizedScalarField k (Icc uIn (-ε) ×ˢ Icc (-S) 0) φ m.scalar) i (u,V)| ≤
        B*V*|u|^(((i:ℝ)+1)*(Elem.b0c n^2+1)+δ₁-1) := by
    have hpoint := hfb hab hT hS hs hr0 m.relativeOpen m.solution
      (fun p hp => m.positive p hp (by simp)) (by omega : i+1 ≤ k) (hrect u hu V hV)
      (Elem.b0c n^2+1) δ₁ (by positivity) (hδ₁₂.trans hδ₂)
      (abs_pos.mpr hu0.ne) hu1 (hV.2.trans (ht.2.trans hT1))
    apply hpoint
    · intro j hj hjk
      exact (h3 u huB j hj hjk).trans (by gcongr)
    · intro j hj
      exact (h4 u huB j hj).trans (by gcongr)
    · intro j hj
      exact (hLU u hu j hj).trans (by gcongr)
    · intro j hj hjk
      exact (hLV u hu j hj hjk).trans (by gcongr)
    · intro j hj
      exact (hLUA u hu V hV j hj).trans (by gcongr)
    · intro j hj hjk
      exact (hLVA u hu V hV j hj hjk).trans (by gcongr)
    · intro j hj hjk
      rw [abs_sub_comm]
      exact (hLRV u hu V hV j hj hjk).trans (by gcongr)
    · intro j hj
      rw [abs_sub_comm]
      exact (hLRU u hu V hV j hj).trans (by gcongr)
  obtain ⟨hp1,hp1b,hrlo,hrhi,hp2,hp3,hlog,hp4,hmix⟩ := hp u hu V hV
  refine ⟨hp1.trans ?_,hp1b.trans ?_,hrlo,hrhi,?_,?_,?_,hp4.trans ?_,?_,?_⟩
  · gcongr
  · gcongr
  · intro i hi
    exact ⟨(hp2 i hi).1.trans (by gcongr), (hp2 i hi).2.trans (by gcongr)⟩
  · have hi : C⁻¹ ≤ A⁻¹ := inv_anti₀ hA hAC
    exact ⟨(by gcongr : C⁻¹*|u|^(Elem.b0c n^2+1-1) ≤
      A⁻¹*|u|^(Elem.b0c n^2+1-1)).trans hp3.1, hp3.2.trans (by gcongr)⟩
  · intro j hj hjk
    exact (hlog j hj hjk).trans (by gcongr)
  · gcongr
  · intro i hi
    exact (hmix i hi).trans (by gcongr)
  · intro i hi
    exact (hf i hi).trans (by gcongr)

end CriticalCollapse.Fb241
