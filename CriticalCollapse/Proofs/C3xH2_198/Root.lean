module

public import CriticalCollapse.Proofs.C3xH2_198.Lapse
public import CriticalCollapse.Proofs.C3xH2_198.Radius
public import CriticalCollapse.Proofs.C3xH2_198.Scalar
public import CriticalCollapse.Proofs.C3xH2_198.OneStep
public import CriticalCollapse.Proofs.C3xH2_198.Start
public import CriticalCollapse.Proofs.C3xH2_198.Fixed
public import CriticalCollapse.Proofs.C3xH2_198.Final

@[expose] public section
namespace CriticalCollapse.C3xH2_198
open Set ZClass ReadyD179 Loc4 Loc4b Flat Abel GtCt14
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node C3X-H2 ( restoring the free
parameter form, 's admissible radius as a gloss): for `Λ < 0`, `α ∈ (1/2,1)`, `β = α-1/2`
and every admissible `κ₂ ≥ 1` there is a threshold `δ_H2(|Λ|,α,κ₂) > 0` (the explicit
`deltaH2`, independent of `η₂` and `F`) such that, for every `η₂ ≥ [F'']_β`, every
`F ∈ C^{2,β}(J)` with `‖F‖_{C²(J)} ≤ κ₂`, every `δ ∈ (0, δ_H2]` and `M̄ = 4(1+|Λ|+κ₂²)`
(`bigM2`; it is admissible: `M̄ ≥ 4(1+|Λ|+‖F‖²_{C²})`):
(gloss) the radius is admissible; for every `X ∈ B(M̄)` with `Z₂(X) < ∞`,
`Z₂(Φ(X)) ≤ C_A η₂ + δ^{1-β}(400𝔩₂⁵ + 1100𝔩₂⁴ Z₂(X))`; `{Z₂ ≤ Z₂*}` is Φ-invariant in `B(M̄)`;
`Σ(F)` exists in `B(M̄)` and every solution `Y` of `U_J` (hence `Σ(F)`) has `Z₂(Y) ≤ Z₂*`;
`∂³r, ∂²ω ∈ Z` and `φ ∈ X_α` (translated-domain carrier clauses); and the scalar correction
satisfies `‖S[N]‖_{X_α} ≤ δ^{1-β}(48L₂³ + 4(72L₂³ + 54𝔩₂²(𝔩₂ + 3Z₂*)))`. -/
theorem c3xH2_root {Λ α : ℝ} (hΛ : Λ < 0) (hα : 1/2 < α) (hα1 : α < 1)
    {κ : ℝ} (hκ1 : 1 ≤ κ) :
    0 < deltaH2 Λ α κ ∧
    ∀ (η t₀ δ : ℝ) (F : ℝ → ℝ),
      ContDiffOn ℝ 2 F (Icc t₀ (t₀+δ)) →
      holderSemi1 (α-1/2) (Icc t₀ (t₀+δ)) (iteratedDerivWithin 2 F (Icc t₀ (t₀+δ))) < ⊤ →
      fC2Norm t₀ δ F ≤ κ → etaJ t₀ δ α 2 F ≤ η → 0 < δ → δ ≤ deltaH2 Λ α κ →
      4*(1+|Λ|+fC2Norm t₀ δ F^2) ≤ bigM2 Λ κ ∧
      (∀ X ∈ gtCt14Ball Λ t₀ δ F (bigM2 Λ κ), zTwo α (deltaJ t₀ δ) X ≠ ⊤ →
        zTwo α (deltaJ t₀ δ) (gtCt14Map Λ t₀ δ F X) ≤
          ENNReal.ofReal (cA α*η+δ^(1-(α-1/2))*
            (400*smallL2 Λ κ^5+1100*smallL2 Λ κ^4*(zTwo α (deltaJ t₀ δ) X).toReal))) ∧
      (∀ X ∈ gtCt14Ball Λ t₀ δ F (bigM2 Λ κ),
        zTwo α (deltaJ t₀ δ) X ≤ ENNReal.ofReal (z2Star Λ α κ η) →
        zTwo α (deltaJ t₀ δ) (gtCt14Map Λ t₀ δ F X) ≤ ENNReal.ofReal (z2Star Λ α κ η)) ∧
      (∃ Y ∈ gtCt14Ball Λ t₀ δ F (bigM2 Λ κ), Y ∈ classUJ Λ F t₀ δ) ∧
      (∀ Y ∈ classUJ Λ F t₀ δ,
        zTwo α (deltaJ t₀ δ) Y ≤ ENNReal.ofReal (z2Star Λ α κ η) ∧
        (∀ w : List Bool, w.length = 3 →
          flatWordDerivative (deltaJ t₀ δ) w Y.1 ∈ zClassSet α (deltaJ t₀ δ)) ∧
        (∀ w : List Bool, w.length = 2 →
          flatWordDerivative (deltaJ t₀ δ) w Y.2.1 ∈ zClassSet α (deltaJ t₀ δ)) ∧
        ContDiffOn ℝ 2 Y.2.2 (deltaJ t₀ δ) ∧
        BddAbove (fieldCkSet 2 (deltaJ t₀ δ) Y.2.2) ∧
        BddAbove (fieldHolderSet 2 (α-1/2) (deltaJ t₀ δ) Y.2.2) ∧
        BddAbove (fieldWeightedSet 2 α (deltaJ t₀ δ) Y.2.2)) ∧
      (∀ X ∈ gtCt14Ball Λ t₀ δ F (bigM2 Λ κ), X ∈ classUJ Λ F t₀ δ →
        fieldCkNorm 2 (deltaJ t₀ δ) (sideS (SmallSet2.scalarSource t₀ δ X)) +
          fieldCombinedSemi 2 (α-1/2) α (deltaJ t₀ δ) (sideS (SmallSet2.scalarSource t₀ δ X)) ≤
          δ^(1-(α-1/2))*(48*bigL2 Λ κ^3+
            4*(72*bigL2 Λ κ^3+54*smallL2 Λ κ^2*
              (smallL2 Λ κ+3*z2Star Λ α κ η)))) := by
  refine ⟨Znorm186.deltaH2_pos Λ α κ, ?_⟩
  intro η t₀ δ F hF hFH hκ2 hηle hδ0 hδ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h0 := fC2Norm_nonneg t₀ δ F
    have hsq : fC2Norm t₀ δ F^2 ≤ κ^2 := by gcongr
    unfold bigM2
    linarith
  · intro X hX hZ
    exact c3xH2_oneStep hΛ hα hα1 hδ0 hF hFH hκ1 hκ2 hηle hδ hX hZ
  · intro X hX hZx
    exact c3xH2_phiInvariant hΛ hα hα1 hδ0 hF hFH hκ1 hκ2 hηle hδ hX hZx
  · obtain ⟨X, hXb, hXc, -, -⟩ := c3xH2_exists_bounded hΛ hα hα1 hδ0 hF hFH hκ1 hκ2 hηle hδ
    exact ⟨X, hXb, hXc⟩
  · intro Y hY
    exact ⟨c3xH2_solutionBound hΛ hα hα1 hδ0 hF hFH hκ1 hκ2 hηle hδ hY,
      c3xH2_classes hΛ hα hα1 hδ0 hF hFH hκ1 hκ2 hηle hδ hY⟩
  · intro X hX hclass
    exact c3xH2_sourceNorm hΛ hα hα1 hδ0 hF hFH hκ1 hκ2 hηle hδ hX hclass

end CriticalCollapse.C3xH2_198
