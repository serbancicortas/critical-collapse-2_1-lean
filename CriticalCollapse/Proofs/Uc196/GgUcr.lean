module

public import CriticalCollapse.Proofs.UcAway193.AwayFromGamma
public import CriticalCollapse.Proofs.ReadyC178.NearGamma
public import CriticalCollapse.Proofs.LocBnc149.BallCore

@[expose] public section

namespace CriticalCollapse.Uc196

open Set Loc4 GtCt14 SmallSet2.Unique

/-- Graph node GG-UCR: `LOC4-UC` at any admissible radius.
For `Λ < 0`, `F ∈ C²(J)`, `M̄ ≥ 4(1+|Λ|+‖F‖²_{C²})` and `δ ≤ δ₁₄(M̄)`:
`𝒰_J = {Σ_{M̄}(F)}` (every `X ∈ 𝒰_J` agrees on `Δ_J` with the GT-CT-14 fixed point
`Σ_{M̄}(F) ∈ 𝔅(M̄) ∩ 𝒰_J`), and `Σ(F)` does not depend on the admissible radius: for any other
admissible `M̄'` with `δ ≤ δ₁₄(M̄')`, any two fixed points in `𝔅(M̄) ∩ 𝒰_J` and `𝔅(M̄') ∩ 𝒰_J`
agree on `Δ_J`. -/
theorem ggUcr {Λ t₀ δ : ℝ} (hΛ : Λ < 0) (hδ : 0 < δ) {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ))) (Mbar : ℝ)
    (hM : 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ Mbar) (hδM : δ ≤ delta14 Mbar) :
    (∃ Sg : Triple, Sg ∈ gtCt14Ball Λ t₀ δ F Mbar ∧
      (EqOn Sg.1 (gtCt14Map Λ t₀ δ F Sg).1 (deltaJ t₀ δ) ∧
        EqOn Sg.2.1 (gtCt14Map Λ t₀ δ F Sg).2.1 (deltaJ t₀ δ) ∧
        EqOn Sg.2.2 (gtCt14Map Λ t₀ δ F Sg).2.2 (deltaJ t₀ δ)) ∧
      Sg ∈ classUJ Λ F t₀ δ ∧
      ∀ X ∈ classUJ Λ F t₀ δ,
        EqOn X.1 Sg.1 (deltaJ t₀ δ) ∧ EqOn X.2.1 Sg.2.1 (deltaJ t₀ δ) ∧
          EqOn X.2.2 Sg.2.2 (deltaJ t₀ δ)) ∧
    ∀ Mbar' : ℝ, 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ Mbar' → δ ≤ delta14 Mbar' →
      ∀ S₁ S₂ : Triple,
        (S₁ ∈ gtCt14Ball Λ t₀ δ F Mbar ∧
          (EqOn S₁.1 (gtCt14Map Λ t₀ δ F S₁).1 (deltaJ t₀ δ) ∧
            EqOn S₁.2.1 (gtCt14Map Λ t₀ δ F S₁).2.1 (deltaJ t₀ δ) ∧
            EqOn S₁.2.2 (gtCt14Map Λ t₀ δ F S₁).2.2 (deltaJ t₀ δ)) ∧
          S₁ ∈ classUJ Λ F t₀ δ) →
        (S₂ ∈ gtCt14Ball Λ t₀ δ F Mbar' ∧
          (EqOn S₂.1 (gtCt14Map Λ t₀ δ F S₂).1 (deltaJ t₀ δ) ∧
            EqOn S₂.2.1 (gtCt14Map Λ t₀ δ F S₂).2.1 (deltaJ t₀ δ) ∧
            EqOn S₂.2.2 (gtCt14Map Λ t₀ δ F S₂).2.2 (deltaJ t₀ δ)) ∧
          S₂ ∈ classUJ Λ F t₀ δ) →
        EqOn S₁.1 S₂.1 (deltaJ t₀ δ) ∧ EqOn S₁.2.1 S₂.2.1 (deltaJ t₀ δ) ∧
          EqOn S₁.2.2 S₂.2.2 (deltaJ t₀ δ) := by
  have key : ∀ M : ℝ, 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ M → δ ≤ delta14 M →
      ∃ Sg : Triple, Sg ∈ gtCt14Ball Λ t₀ δ F M ∧
      (EqOn Sg.1 (gtCt14Map Λ t₀ δ F Sg).1 (deltaJ t₀ δ) ∧
        EqOn Sg.2.1 (gtCt14Map Λ t₀ δ F Sg).2.1 (deltaJ t₀ δ) ∧
        EqOn Sg.2.2 (gtCt14Map Λ t₀ δ F Sg).2.2 (deltaJ t₀ δ)) ∧
      Sg ∈ classUJ Λ F t₀ δ ∧
      ∀ X ∈ classUJ Λ F t₀ δ,
        EqOn X.1 Sg.1 (deltaJ t₀ δ) ∧ EqOn X.2.1 Sg.2.1 (deltaJ t₀ δ) ∧
          EqOn X.2.2 Sg.2.2 (deltaJ t₀ δ) := by
    intro M hM hδM
    obtain ⟨-, -, hmain⟩ :=
      LocBnc149.loc4Rad (t₀ := t₀) (δ := δ) (Mbar := M) hΛ hδ hF hM
    obtain ⟨sm, hsm, -⟩ := hmain t₀ δ hδ hδM
    obtain ⟨hSball, hSfix, hScls, hSuniq, -⟩ := hsm F hF hM
    exact ⟨sm F, hSball, hSfix, hScls, hSuniq⟩
  refine ⟨key Mbar hM hδM, ?_⟩
  intro Mbar' hM' hδM' S₁ S₂ h₁ h₂
  obtain ⟨Sg, -, -, -, hSg⟩ := key Mbar' hM' hδM'
  obtain ⟨a1, a2, a3⟩ := hSg S₁ h₁.2.2
  obtain ⟨b1, b2, b3⟩ := hSg S₂ h₂.2.2
  exact ⟨fun p hp => (a1 hp).trans (b1 hp).symm, fun p hp => (a2 hp).trans (b2 hp).symm,
    fun p hp => (a3 hp).trans (b3 hp).symm⟩

end CriticalCollapse.Uc196
