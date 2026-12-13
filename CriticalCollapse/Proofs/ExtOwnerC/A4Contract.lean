module

public import CriticalCollapse.Proofs.ExtOwnerC.DifferenceComplete

@[expose] public section
namespace CriticalCollapse.ExtOwnerC
open Set P51x289

/-- Graph node P:main-proposition-exterior-region#difference-improve-a4.
Only the source A3d assumption is retained on the subrectangle. All other
estimates are supplied internally by the closed actual-family bootstrap.
The route is acyclic: the latter uses the separate conditional P5IMP-DA4
energy lemma, whose source contract permits the full bootstrap. The raw
coefficient precedes every exponent; only the smallness thresholds depend
on the exponent choices. Complete SM51 and all subrectangles are retained. -/
theorem mainPropositionExteriorRegion_differenceImproveA4
    (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k) (Λ κ C_H : ℝ)
    (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H) :
    ∃ K : ℝ, 0 < K ∧
    ∀ χ η₁ η₂ η₃ η₄ : ℝ,
    0 < χ → 0 < η₁ → η₁ < η₂ → η₂ < η₄ → 0 < η₃ → η₃ < η₄ →
    η₄ < Elem.b0c n^2+1-χ →
    ∃ U Vstar : ℝ, 0 < U ∧ U ≤ 1/2 ∧ 0 < Vstar ∧ Vstar ≤ 1 ∧
    ∀ a₀ δ ε T : ℝ,
    0 < δ → δ < ε → ε < -a₀ → |a₀| ≤ U → 0 < T → T ≤ Vstar →
    ∀ B : ExteriorBackground k n Λ κ C_H a₀,
    ∀ F : ExteriorAuxiliaryFamily B T,
    let D := exteriorAux a₀ ε T
    let w := Elem.b0c n^2+1
    let Φ := fun p => F.scalar δ p-F.scalar ε p
    ∀ a ∈ Icc a₀ (-ε), ∀ t ∈ Icc 0 T,
    (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i : ℕ, i+1 ≤ k →
      incomingDifferenceEnergy D Φ a₀ ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₃)) →
    (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i : ℕ, i+1 ≤ k →
      outgoingDifferenceEnergy D Φ ε i u V ≤ K*ε^(2*χ)*V^2*|u|^(2*((i:ℝ)+1)*w-2*χ)) ∧
    (K*(|a₀|^(2*(w-χ-η₄))+|a₀|^(η₄-η₃)+|a₀|^(w-χ-η₂)+
      |a₀|^(η₄-η₂)+|a₀|^(η₂-η₁)+|a₀|^w) ≤ 1/2 →
      ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i : ℕ, i+1 ≤ k →
      outgoingDifferenceEnergy D Φ ε i u V ≤ (1/2)*ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₄)) := by
  obtain ⟨K,Ua,Va,hK,hUa,hUa1,hVa,hVa1,ha4⟩ :=
    p5impDa4_actualFamily n k hn hk Λ κ C_H hΛ hκ hCH
  refine ⟨K,hK,?_⟩
  intro χ η₁ η₂ η₃ η₄ hχ hη₁ hη₁₂ hη₂₄ hη₃ hη₃₄ hη₄
  let ζ := min η₁ η₃/2
  have hζ : 0 < ζ := div_pos (lt_min hη₁ hη₃) (by norm_num)
  have hζ₁ : ζ < η₁ := by
    have hh := min_le_left η₁ η₃
    dsimp [ζ]
    linarith only [hh,hη₁]
  obtain ⟨C_PRE,Cd,Ub,Vb,_hPRE,_hCd,hUb,_hUb1,hVb,_hVb1,hboot⟩ :=
    exteriorDifference_bootstrap n k hn hk Λ κ C_H χ η₁ η₂ ζ η₄
      hΛ hκ hCH hχ hζ hζ₁ hη₁₂ hη₂₄ hη₄
  refine ⟨min Ua Ub,min Va Vb,lt_min hUa hUb,(min_le_left _ _).trans hUa1,
    lt_min hVa hVb,(min_le_left _ _).trans hVa1,?_⟩
  intro a₀ δ ε T hδ hδε hεin haU hT hTV B F
  dsimp only
  intro a ha t ht hA3
  have hb := (hboot a₀ δ ε T hδ hδε hεin (haU.trans (min_le_right _ _)) hT
    (hTV.trans (min_le_right _ _)) B F).2.1
  apply ha4 a₀ δ ε T χ η₁ η₂ η₃ η₄ hδ hδε hεin (haU.trans (min_le_left _ _)) hT
    (hTV.trans (min_le_left _ _)) hχ hη₁ hη₁₂ hη₂₄ hη₃ hη₃₄ hη₄ B F a ha t ht
  intro u hu V hV i hi
  have hu₀ : u ∈ Icc a₀ (-ε) := ⟨ha.1.trans hu.1,hu.2⟩
  have hV₀ : V ∈ Icc 0 T := ⟨hV.1,hV.2.trans ht.2⟩
  have hh := hb u hu₀ V hV₀ i hi
  exact ⟨hh.1,hh.2.1,hA3 u hu V hV i hi,hh.2.2.2.1⟩

end CriticalCollapse.ExtOwnerC
