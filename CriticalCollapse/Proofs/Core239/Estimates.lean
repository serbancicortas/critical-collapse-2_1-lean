module

public import CriticalCollapse.Proofs.Core239.Constants

@[expose] public section
namespace CriticalCollapse.Core239
open Set YClass GtCt14 Loc4 ReadyD179 Flat Abel Ctr220 GAb1

/-- Graph node GT-CT-CORE, A0 and A-INV:
the generic cone map and trace-map invariance under the common source threshold. -/
theorem gtCtCore_invariance {Λ α L Mhat δ : ℝ} {ψ F : ℝ → ℝ}
    (hΛ : Λ < 0) (hα : 1 / 2 < α ∧ α < 1) (_hL : 0 < L) (_hL1 : L ≤ 1)
    (hψ : MemY α L ψ) (hψM : yNorm α L ψ ≤ Mhat) (hδ : 0 < δ)
    (hδstar : δ ≤ deltaStar Λ α Mhat)
    (hδL : 17 / 32 * δ ≤ L)
    (hF : MemC2Holder (α - 1 / 2) δ F) (_hF0 : F 0 = ψ 0)
    (hFK : ckNorm 2 δ F + holderSemi (α - 1 / 2) δ (iteratedDerivWithin 2 F (Icc 0 δ)) ≤
      Inv216.ballRadius α Mhat) :
    (∃ X : Triple, X ∈ classUJ Λ F 0 δ) ∧
    ∀ X : Triple, X ∈ classUJ Λ F 0 δ →
      (ContDiffOn ℝ 3 (GtCore148.centreConeRadius X) (Icc 0 δ) ∧
        GtCore148.centreConeRadius X 0 = 0 ∧
        (∀ v ∈ Icc 0 δ, 15 / 32 ≤ derivWithin (GtCore148.centreConeRadius X) (Icc 0 δ) v ∧
          derivWithin (GtCore148.centreConeRadius X) (Icc 0 δ) v ≤ 17 / 32) ∧
        (∀ v ∈ Icc 0 δ,
          |iteratedDerivWithin 2 (GtCore148.centreConeRadius X) (Icc 0 δ) v| ≤ 1 / 2) ∧
        (∀ v ∈ Icc 0 δ, |iteratedDerivWithin 3 (GtCore148.centreConeRadius X) (Icc 0 δ) v| ≤
          bigM2 Λ (Inv216.ballRadius α Mhat)) ∧
        GtCore148.centreConeRadius X '' Icc 0 δ ⊆ Icc 0 (17 / 32 * δ) ∧
        Icc 0 (17 / 32 * δ) ⊆ Icc 0 L) ∧
      (MemY α δ (fun v => ψ (GtCore148.centreConeRadius X v)) ∧
        yNorm α δ (fun v => ψ (GtCore148.centreConeRadius X v)) ≤
          9 * Mhat + δ ^ (1 - (α - 1 / 2)) * bigM2 Λ (Inv216.ballRadius α Mhat) * Mhat) ∧
      (MemY α δ (GtCore148.centreCorrection δ X) ∧
        yNorm α δ (GtCore148.centreCorrection δ X) ≤
          4 * Inv216.cSN2 Λ α (Inv216.ballRadius α Mhat) (Inv216.ballRadius α Mhat) * δ ^ (1 - (α - 1 / 2))) ∧
      (MemC2Holder (α - 1 / 2) δ (abelInverse δ (fun v =>
          ψ (GtCore148.centreConeRadius X v) - GtCore148.centreCorrection δ X v)) ∧
        abelInverse δ (fun v => ψ (GtCore148.centreConeRadius X v) -
          GtCore148.centreCorrection δ X v) 0 = ψ 0 ∧
        ckNorm 2 δ (abelInverse δ (fun v => ψ (GtCore148.centreConeRadius X v) -
            GtCore148.centreCorrection δ X v)) +
          holderSemi (α - 1 / 2) δ (iteratedDerivWithin 2 (abelInverse δ (fun v =>
            ψ (GtCore148.centreConeRadius X v) - GtCore148.centreCorrection δ X v)) (Icc 0 δ)) ≤
          Inv216.ballRadius α Mhat) := by
  exact Inv216.gtCtMainInvariance hΛ hα _hL _hL1 hψ hψM hδ
    (hδstar.trans (deltaStar_le_invariance Λ α Mhat)) hδL hF _hF0 hFK

/-- Graph node GT-CT-CORE, A-CTR:
the full displayed contraction chain under the same common source threshold. -/
theorem gtCtCore_contraction {Λ α L Mhat δ : ℝ} {ψ F₁ F₂ : ℝ → ℝ}
    (hΛ : Λ < 0) (hα : 1 / 2 < α ∧ α < 1) (hL : 0 < L) (hL1 : L ≤ 1)
    (hψ : MemY α L ψ) (hψM : yNorm α L ψ ≤ Mhat) (hδ : 0 < δ)
    (hδstar : δ ≤ deltaStar Λ α Mhat)
    (hδL : 17 / 32 * δ ≤ L)
    (hF₁ : MemC2Holder (α - 1 / 2) δ F₁) (hF₁0 : F₁ 0 = ψ 0)
    (hF₁K : ckNorm 2 δ F₁ + holderSemi (α - 1 / 2) δ (iteratedDerivWithin 2 F₁ (Icc 0 δ)) ≤
      Inv216.ballRadius α Mhat)
    (hF₂ : MemC2Holder (α - 1 / 2) δ F₂) (hF₂0 : F₂ 0 = ψ 0)
    (hF₂K : ckNorm 2 δ F₂ + holderSemi (α - 1 / 2) δ (iteratedDerivWithin 2 F₂ (Icc 0 δ)) ≤
      Inv216.ballRadius α Mhat) :
    (∃ X : Triple, X ∈ classUJ Λ F₁ 0 δ) ∧ (∃ X : Triple, X ∈ classUJ Λ F₂ 0 δ) ∧
    ∀ X₁ : Triple, X₁ ∈ classUJ Λ F₁ 0 δ → ∀ X₂ : Triple, X₂ ∈ classUJ Λ F₂ 0 δ →
      sourceC1HolderNorm (α - 1 / 2) δ (fun v =>
        abelInverse δ (fun v => ψ (GtCore148.centreConeRadius X₁ v) -
          GtCore148.centreCorrection δ X₁ v) v -
        abelInverse δ (fun v => ψ (GtCore148.centreConeRadius X₂ v) -
          GtCore148.centreCorrection δ X₂ v) v) ≤
        ctxAb1CA α * (1344 * Mhat * kK Λ α Mhat ^ 4 * δ +
          2 * cX1 Λ α Mhat * δ ^ (1 - (α - 1 / 2))) *
          sourceC1HolderNorm (α - 1 / 2) δ (fun v => F₁ v - F₂ v) ∧
      ctxAb1CA α * (1344 * Mhat * kK Λ α Mhat ^ 4 * δ +
          2 * cX1 Λ α Mhat * δ ^ (1 - (α - 1 / 2))) *
          sourceC1HolderNorm (α - 1 / 2) δ (fun v => F₁ v - F₂ v) ≤
        1 / 2 * sourceC1HolderNorm (α - 1 / 2) δ (fun v => F₁ v - F₂ v) := by
  exact Ctr220.gtCtMainContraction hΛ hα hL hL1 hψ hψM hδ
    (hδstar.trans (deltaStar_le_contraction Λ α Mhat)) hδL
    hF₁ hF₁0 hF₁K hF₂ hF₂0 hF₂K

end CriticalCollapse.Core239
