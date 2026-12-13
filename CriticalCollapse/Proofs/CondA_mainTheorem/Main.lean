module

public import CriticalCollapse.Proofs.Skel.COV_ROOT
import CriticalCollapse.Proofs.B0ChainC.BackgroundSource

@[expose] public section

namespace CriticalCollapse.Cond

set_option autoImplicit false

/-- Choose a standing B0 background in the admissible range for root realization. -/
theorem A_mainTheorem_of_skel (h_COV_ROOT : CriticalCollapse.Skel.COV_ROOT) (Λ : ℝ) (hΛ : Λ < 0) (n : ℕ) (hn : 4 ≤ n) :
    ∃ r₀ > 0, ∀ rIn ∈ Set.Ioo 0 r₀, ∃ ε > 0, ∃ φ : ℝ → ℝ → ℝ,
      DataFamilyRegularity ε rIn φ ∧
      (∀ lam ∈ Set.Ioo (-ε) ε, ∃ (D : Set (ℝ × ℝ)) (Ω2 r ψ : ℝ × ℝ → ℝ),
          IsMaximalDevelopment 3 Λ rIn (φ lam) D Ω2 r ψ) ∧
      (∀ (D : Set (ℝ × ℝ)) (Ω2 r ψ : ℝ × ℝ → ℝ),
          IsMaximalDevelopment 3 Λ rIn (φ 0) D Ω2 r ψ → IsLocallyNaked rIn D r) ∧
      (∀ lam ∈ Set.Ioo (-ε) 0, ∀ (D : Set (ℝ × ℝ)) (Ω2 r ψ : ℝ × ℝ → ℝ),
          IsMaximalDevelopment 3 Λ rIn (φ lam) D Ω2 r ψ → ¬ FormsSingularity rIn D) ∧
      (∀ lam ∈ Set.Ioo 0 ε, ∀ (D : Set (ℝ × ℝ)) (Ω2 r ψ : ℝ × ℝ → ℝ),
          IsMaximalDevelopment 3 Λ rIn (φ lam) D Ω2 r ψ →
            HasTrappedCircle D r ∧ HasSpacelikeOnlySingularity rIn D r) ∧
      (∀ (D : Set (ℝ × ℝ)) (Ω2 r ψ : ℝ × ℝ → ℝ),
          IsMaximalDevelopment 3 Λ rIn (φ 0) D Ω2 r ψ →
            ∃ b ∈ centerEndpoint D, ∀ s : ℝ, (s, s) ∈ D →
              ψ (s, s) = -Real.sqrt ((2 * n - 1) / (2 * n)) *
                Real.log (∫ σ in s..b.1, Real.sqrt (Ω2 (σ, σ)))) := by
  obtain ⟨UB0, Vstar, κ, CE, CI, hUB0, hVstar, _, _, _, hBackground⟩ :=
    B0ChainC.b0Bg_source n hn Λ hΛ
  obtain ⟨U, hU, W, hW, hRoot⟩ := h_COV_ROOT Λ hΛ n hn κ CE CI
  let uIn₀ := -min UB0 U
  let V₀ := min Vstar W
  have huIn₀ : uIn₀ ∈ Set.Ico (-U) 0 :=
    ⟨neg_le_neg (min_le_right UB0 U), neg_lt_zero.mpr (lt_min hUB0 hU.1)⟩
  have huB0 : |uIn₀| ≤ UB0 := by
    simpa only [uIn₀, abs_neg, abs_of_pos (lt_min hUB0 hU.1)] using min_le_left UB0 U
  have hV₀ : V₀ ∈ Set.Ioc 0 W := ⟨lt_min hVstar hW, min_le_right Vstar W⟩
  obtain ⟨Ωbg, rbg, φbg, hBg⟩ :=
    hBackground uIn₀ V₀ huB0 huIn₀.2 hV₀.1 (min_le_left Vstar W)
  obtain ⟨r₀, hr₀, _, hFamily⟩ := hRoot uIn₀ huIn₀ V₀ hV₀ Ωbg rbg φbg hBg
  exact ⟨r₀, hr₀, hFamily⟩

end CriticalCollapse.Cond
