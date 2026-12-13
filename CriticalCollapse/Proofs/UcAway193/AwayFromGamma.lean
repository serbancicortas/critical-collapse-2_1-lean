module

public import CriticalCollapse.Proofs.Loc4Uc185.AwayFromGamma
public import CriticalCollapse.Proofs.LocBnc149.BallCore

@[expose] public section

namespace CriticalCollapse.UcAway193

open Set Loc4 GtCt14 SmallSet2.Unique

/-- Graph node LOC4-UC#away-from-gamma. Standing setting as in the
landed `LOC4-UC#near-gamma` (`ReadyC178.locUCNearGamma_root`): `Λ < 0`, `J = [t₀,t₀+δ]`,
`F ∈ C²(J)`, `M = 4(1+|Λ|+‖F‖²_{C²})`, `δ ≤ δ₁₄(M)`, and the single unknown `X ∈ 𝒰_J`.
The comparison object is `Σ(F)`, the GT-CT-14 fixed point in `𝔅(M)` (obtained from the landed
GT-CT-14 via LOC4-RAD, and a member of `𝒰_J`); no second class member is assumed.
Conclusion: `X = Σ(F)` on all of `Δ_J` (direct whole-triangle uniqueness from `X ∈ 𝒰_J`; the
redundant near-Γ antecedent of the CS189 export is removed, per). -/
theorem loc4UcAwayFromGamma {Λ t₀ δ : ℝ} (hΛ : Λ < 0) (hδ : 0 < δ) {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ))) (M : ℝ)
    (hM : M = 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2)) (hδM : δ ≤ delta14 M)
    {X : Triple} (hX : X ∈ classUJ Λ F t₀ δ) :
    ∃ Sg : Triple, Sg ∈ gtCt14Ball Λ t₀ δ F M ∧
      (EqOn Sg.1 (gtCt14Map Λ t₀ δ F Sg).1 (deltaJ t₀ δ) ∧
        EqOn Sg.2.1 (gtCt14Map Λ t₀ δ F Sg).2.1 (deltaJ t₀ δ) ∧
        EqOn Sg.2.2 (gtCt14Map Λ t₀ δ F Sg).2.2 (deltaJ t₀ δ)) ∧
      Sg ∈ classUJ Λ F t₀ δ ∧
      (EqOn X.1 Sg.1 (deltaJ t₀ δ) ∧ EqOn X.2.1 Sg.2.1 (deltaJ t₀ δ) ∧
        EqOn X.2.2 Sg.2.2 (deltaJ t₀ δ)) := by
  obtain ⟨-, -, hmain⟩ :=
    LocBnc149.loc4Rad (t₀ := t₀) (δ := δ) (Mbar := M) hΛ hδ hF (le_of_eq hM.symm)
  obtain ⟨sm, hsm, -⟩ := hmain t₀ δ hδ hδM
  obtain ⟨hSball, hSfix, hScls, hSuniq, -⟩ := hsm F hF (le_of_eq hM.symm)
  exact ⟨sm F, hSball, hSfix, hScls, hSuniq X hX⟩

end CriticalCollapse.UcAway193
