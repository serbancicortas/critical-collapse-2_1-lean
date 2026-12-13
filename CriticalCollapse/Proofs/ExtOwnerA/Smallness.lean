module

public import CriticalCollapse.Proofs.P5a288.Smallness
public import CriticalCollapse.Proofs.Bt233.Edges

@[expose] public section
namespace CriticalCollapse.ExtOwnerA

/-- Graph node P:main-proposition-auxiliary-exterior-region#smallness-choice
(source L1986,L2126; P51-P52-IMPROVE L38–40): one independent pair of
thresholds enforces all four SM52 requirements and the inherited energy
and preliminary caps. Epsilon is universally quantified after the choices. -/
theorem mainPropositionAuxiliaryExteriorRegion_smallnessChoice
    (w δ₁ δ₂ K₄ K₃ C₃ M₁ Ucap Vcap : ℝ)
    (hδ₁ : 1 < δ₁) (hδ₁₂ : δ₁ < δ₂) (hδ₂ : δ₂ < w)
    (hK₄ : 0 ≤ K₄) (hK₃ : 0 ≤ K₃) (hUcap : 0 < Ucap) (hVcap : 0 < Vcap) :
    ∃ U Vstar : ℝ, 0 < U ∧ U ≤ 1/2 ∧ U ≤ Ucap ∧
      0 < Vstar ∧ Vstar ≤ 1 ∧ Vstar ≤ Vcap ∧
    ∀ uIn V₀ : ℝ, uIn < 0 → |uIn| ≤ U → 0 ≤ V₀ → V₀ ≤ Vstar →
    ∀ ε : ℝ, 0 < ε → ε < -uIn →
      K₄*V₀*|uIn|^(2*δ₁) ≤ 1/2 ∧ K₃*V₀*|uIn|^δ₁ ≤ 1/2 ∧
      C₃*|uIn|^(w-δ₂) ≤ 1/2 ∧ M₁*|uIn|^(δ₂-δ₁) ≤ 1/2 := by
  obtain ⟨U,Vstar,hU,hUhalf,hUcap',hV,hVone,hVcap',hsmall⟩ :=
    P5a288.mainPropositionAuxiliaryExteriorRegion_smallnessChoice
      w δ₁ δ₂ K₄ K₃ C₃ M₁ Ucap Vcap (by linarith) hδ₁₂ hδ₂ hK₄ hK₃ hUcap hVcap
  refine ⟨U,Vstar,hU,hUhalf,hUcap',hV,hVone,hVcap',?_⟩
  intro uIn V₀ huIn huU hV₀ hVV ε _hε _hεin
  exact hsmall |uIn| V₀ (abs_pos.mpr huIn.ne) huU hV₀ hVV

/-- Graph node P:main-proposition-auxiliary-exterior-region#smallness-choice
(source L2045–2046 and L2126): choosing the canonical exponents in terms
of n removes any independent exponent parameter from the thresholds.
The caps and coefficients are the inherited background-dependent ones. -/
theorem mainPropositionAuxiliaryExteriorRegion_smallnessChoice_canonical
    (n : ℕ) (hn : 4 ≤ n) (K₄ K₃ C₃ M₁ Ucap Vcap : ℝ)
    (hK₄ : 0 ≤ K₄) (hK₃ : 0 ≤ K₃) (hUcap : 0 < Ucap) (hVcap : 0 < Vcap) :
    let w := Elem.b0c n^2+1
    let δ₁ := 1+Elem.b0c n^2/3
    let δ₂ := 1+2*Elem.b0c n^2/3
    ∃ U Vstar : ℝ, 0 < U ∧ U ≤ 1/2 ∧ U ≤ Ucap ∧
      0 < Vstar ∧ Vstar ≤ 1 ∧ Vstar ≤ Vcap ∧
    ∀ uIn V₀ : ℝ, uIn < 0 → |uIn| ≤ U → 0 ≤ V₀ → V₀ ≤ Vstar →
    ∀ ε : ℝ, 0 < ε → ε < -uIn →
      K₄*V₀*|uIn|^(2*δ₁) ≤ 1/2 ∧ K₃*V₀*|uIn|^δ₁ ≤ 1/2 ∧
      C₃*|uIn|^(w-δ₂) ≤ 1/2 ∧ M₁*|uIn|^(δ₂-δ₁) ≤ 1/2 := by
  obtain ⟨hδ₁,hδ₁₂,hδ₂⟩ := Bt233.bootstrap_exponents n hn
  exact mainPropositionAuxiliaryExteriorRegion_smallnessChoice
    _ _ _ K₄ K₃ C₃ M₁ Ucap Vcap hδ₁ hδ₁₂ hδ₂ hK₄ hK₃ hUcap hVcap

end CriticalCollapse.ExtOwnerA
