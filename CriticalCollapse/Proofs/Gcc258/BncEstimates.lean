module

public import CriticalCollapse.Proofs.Bnc255.Root

@[expose] public section
namespace CriticalCollapse.Gcc258
open Set Loc4 Loc4b GtCt14 SmallSet2.Unique Bnc238 Bnc255

/-- Graph node BNC09-01S(a): the
order-two bounds of every centre solution at any admissible uniform radius.
This is the analytic statement before specializing to the logarithmic
family and its explicit uniform datum constants. -/
theorem bnc0901S_ball {Λ M t₀ δ : ℝ} (hΛ : Λ < 0) (hδ : 0 < δ)
    (hδ14 : δ ≤ delta14' M) {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 3 F (Icc t₀ (t₀+δ)))
    (hMF : 4*(1+|Λ|+fC2Norm t₀ δ F^2) ≤ M)
    {X : Triple} (hX : X ∈ classUJ Λ F t₀ δ) :
    (∀ p ∈ deltaJ t₀ δ, ∀ d₁ d₂ d₃ : Bool,
      |pd (deltaJ t₀ δ) d₁ (pd (deltaJ t₀ δ) d₂ (pd (deltaJ t₀ δ) d₃ X.1)) p| ≤ M) ∧
    (∀ p ∈ deltaJ t₀ δ, ∀ d₁ d₂ : Bool,
      |pd (deltaJ t₀ δ) d₁ (pd (deltaJ t₀ δ) d₂ X.2.1) p| ≤ M) ∧
    (∀ p ∈ deltaJ t₀ δ, ∀ d₁ d₂ : Bool,
      |pd (deltaJ t₀ δ) d₁ (pd (deltaJ t₀ δ) d₂ X.2.2) p| ≤ 1+fC2Norm t₀ δ F) ∧
    (∀ p ∈ deltaJ t₀ δ, p.1/2 ≤ X.1 p) := by
  have hm : 0 ≤ M := by nlinarith [abs_nonneg Λ,sq_nonneg (fC2Norm t₀ δ F)]
  have hd := (delta14'_spec hm hδ14).1
  obtain ⟨_,hdM,_,_,_,_,_,hB,_,_⟩ := bnc0900_subtriangle_setup
    hΛ hδ hd hF hMF hX (h := 0) hδ (Subset.refl _) (by simp)
  refine ⟨hB.2.2.1,hB.2.2.2.1,?_,?_⟩
  · intro p hp a b
    simpa only [add_comm] using ball_scalar_pd2 hδ (hF.of_le (by norm_num)) hB a b hp
  · intro p hp
    exact gtCt14_radius_ge_half hδ hX (fun q hq => hB.2.2.1 q hq true true true)
      (ball_small_parameters hδ hdM hMF).2.2.2 hp

/-- Graph node BNC09-01S(c), time-containing derivatives: the exact BNC09-00 sum norm bounds every third scalar
partial containing a time derivative and the combined lapse/radius
time-containing top derivatives. All derivatives are within the closed
triangle, so the bound includes the apex and both characteristic edges. -/
theorem bnc0901S_timeJets {Λ M t₀ δ : ℝ} (hΛ : Λ < 0) (hδ : 0 < δ)
    (hδ14 : δ ≤ delta14' M) {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 3 F (Icc t₀ (t₀+δ)))
    (hMF : 4*(1+|Λ|+fC2Norm t₀ δ F^2) ≤ M)
    {X : Triple} (hX : X ∈ classUJ Λ F t₀ δ) :
    ContDiffOn ℝ 3 X.2.2 (deltaJ t₀ δ) ∧ ContDiffOn ℝ 3 X.2.1 (deltaJ t₀ δ) ∧
    ContDiffOn ℝ 4 X.1 (deltaJ t₀ δ) ∧
    (∀ p ∈ deltaJ t₀ δ, ∀ d₁ d₂ : Bool,
      |pd (deltaJ t₀ δ) d₁ (pd (deltaJ t₀ δ) d₂ (partialV (deltaJ t₀ δ) X.2.2)) p| ≤
        bnc0900DerivativeConstant M * fC3Norm t₀ δ F) ∧
    (∀ p ∈ deltaJ t₀ δ, ∀ d₁ d₂ d₃ : Bool,
      |pd (deltaJ t₀ δ) d₁ (pd (deltaJ t₀ δ) d₂ (partialV (deltaJ t₀ δ) X.2.1)) p| +
      |pd (deltaJ t₀ δ) d₁ (pd (deltaJ t₀ δ) d₂
        (pd (deltaJ t₀ δ) d₃ (partialV (deltaJ t₀ δ) X.1))) p| ≤
        bnc0900DerivativeConstant M * fC3Norm t₀ δ F) := by
  obtain ⟨cf,cw,cr,Y,hY,dt,_,hb⟩ := bnc0900_freeRadius hΛ hδ hδ14 hF hMF hX
  have cy := bPrime_regular hδ hF hY
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  have hc := isCompact_deltaJ t₀ δ
  have n1 := Inv.fieldOrderNorm_nonneg 3 (deltaJ t₀ δ) Y.1
  have n2 := Inv.fieldOrderNorm_nonneg 2 (deltaJ t₀ δ) Y.2.1
  have n3 := Inv.fieldOrderNorm_nonneg 2 (deltaJ t₀ δ) Y.2.2
  refine ⟨cf,cw,cr,?_,?_⟩
  · intro p hp a b
    rw [pd_congr a (pd_congr b dt.2.2) hp]
    have H := abs_pd2_le_fieldOrderNorm hc hu cy.2.2 hp a b
    linarith
  · intro p hp a b c
    rw [pd_congr a (pd_congr b dt.2.1) hp,pd3_congr a b c dt.1 hp]
    have H1 := abs_pd2_le_fieldOrderNorm hc hu cy.2.1 hp a b
    have H2 := abs_pd3_le_fieldOrderNorm hc hu cy.1 hp a b c
    linarith

end CriticalCollapse.Gcc258
