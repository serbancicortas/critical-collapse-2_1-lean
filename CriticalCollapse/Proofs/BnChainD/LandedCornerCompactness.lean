module

public import CriticalCollapse.Proofs.BnChainD.CornerJetBounds

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set GGGou2 GtCt14 B03265 Loc4 CentreExt Gcc258 SmallSet2.Unique

/-- Graph node BNC09-06. Specialize the
landed BNC09-03 estimate to the fixed translated quadrant for every
member of the retained compact parameter window. The order-two
incoming agreement and order-three outgoing data are the source
inputs to that estimate. Bounds are chosen before the square and
the parameter, and the original corner estimates are retained. -/
theorem bnc0906_quadrant_bounds_from_landed_bnc0903
    {q Λ a εa εb ε₂ εStar KC : ℝ} {P : ℝ → Prop}
    (hq : 0 ≤ q) (hΛ : Λ < 0) (hab : εa ≤ εb)
    (hJ : Icc εa εb ⊆ Ioo 0 (bncFamilyCutoff (Elem.eps1 a) ε₂ εStar P))
    (ha : a < 0) (ha1 : |a| < 1) (hKC : 0 ≤ KC) :
    ∃ C > 0, ∃ η₂ > 0,
      η₂ ≤ bncCornerEta0 q Λ a εa εb ∧
      η₂ ≤ cornerUniquenessSize Λ (max C (bncCornerKL2 q Λ εa)) ∧
      ∀ η > 0, η+η ≤ η₂ → ∀ ε ∈ Icc εa εb,
      let c := Elem.uEps ε
      let η₀ := bncCornerEta0 q Λ a εa εb
      let S := centreTriangle (c-η₀) (c+η₀)
      let X := bncCornerSigma q Λ a εa εb ε
      let D := cornerNullRectangle c η η
      let Q := AxcK3Verified.quadrant η
      let T := bnc0906Translate c
      ∀ Ω r φ : ℝ × ℝ → ℝ,
      let ω := fun p => Real.log (Ω p)
      IsDoubleNullSolution 2 Λ D Ω r φ →
      (∀ u ∈ Icc (c-η) c, ∀ w : List Bool, w.length ≤ 2 →
        wordPartial D w r (u,c) = wordPartial S w (toNullField X.1) (u,c) ∧
        wordPartial D w ω (u,c) = wordPartial S w (toNullField X.2.1) (u,c) ∧
        wordPartial D w φ (u,c) = wordPartial S w (toNullField X.2.2) (u,c)) →
      ContDiffOn ℝ 3 (fun t => φ (c,c+t)) (Icc 0 η) →
      ContDiffOn ℝ 3 (fun t => ω (c,c+t)) (Icc 0 η) →
      ContDiffOn ℝ 4 (fun t => r (c,c+t)) (Icc 0 η) →
      YClass.ckNorm 3 η (fun t => φ (c,c+t)) +
        YClass.ckNorm 3 η (fun t => ω (c,c+t)) +
        YClass.ckNorm 4 η (fun t => r (c,c+t)) ≤ KC+1 →
      (Inv.fieldCkNorm 2 D φ + Inv.fieldCkNorm 2 D ω + Inv.fieldCkNorm 3 D r ≤ C ∧
        (∀ p ∈ D, (1/4 : ℝ) ≤ -partialU D r p ∧ -partialU D r p ≤ 1 ∧
          (1/4 : ℝ) ≤ partialV D r p ∧ partialV D r p ≤ 1) ∧
        (∀ p ∈ D, (p.2-p.1)/4 ≤ r p) ∧
        (∀ p ∈ D, C⁻¹ ≤ Ω p ∧ Ω p ≤ C)) ∧
      JetDist 3 Q (r ∘ T) (fun _ => 0) C ∧
      JetDist 2 Q (ω ∘ T) (fun _ => 0) C ∧
      JetDist 2 Q (φ ∘ T) (fun _ => 0) C ∧
      ∀ z ∈ Q, (1/4 : ℝ)*(z.1+z.2) ≤ r (T z) := by
  obtain ⟨C,hC,η₂,hη₂,hη₀,huniq,hcorner⟩ :=
    B03265.bnc0903 hq hΛ hab hJ ha ha1 hKC
  refine ⟨C,hC,η₂,hη₂,hη₀,huniq,?_⟩
  intro η hη hsize ε hε c η₀ S X D Q T Ω r φ ω hsol he₁ hφtr hωtr hrtr he₂
  have hraw := hcorner ε hε η η hη.le hη.le hsize Ω r φ hsol he₁ hφtr hωtr hrtr he₂
  exact ⟨hraw, bnc0906_corner_compactness_bounds (c := c) hη hsol hraw.1 hraw.2.2.1⟩

end CriticalCollapse.BnChainD
