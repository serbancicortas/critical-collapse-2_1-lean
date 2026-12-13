module

public import CriticalCollapse.Proofs.Znorm186.ScalarProducts
public import CriticalCollapse.Proofs.Znorm186.QuotientFirst
public import CriticalCollapse.Proofs.Znorm186.AverageSecond
public import CriticalCollapse.Proofs.Znorm186.JetBounds

@[expose] public section
namespace CriticalCollapse.Znorm186
open Set ZClass ReadyD179 CtxSmall3 CtxSmall CtxSmall2 SmallSet2 Loc4 Loc4b CentreExt DoubleNull
open Loc4Tame157 Loc4D3 _root_.CriticalCollapse.Inv

/-- Graph node CTX-MT2: the actual scalar
source derivative satisfies `2ℓ³+4ℓ²(T+3Z₂)`. Every lower and top
factor is derived from the source κ, Z₁, T(X), and Z₂ bounds. -/
theorem ctxMt2_scalarSource_first_zNorm {Λ t₀ δ α k z₁ Z : ℝ} {F : ℝ → ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hα : 1/2 < α) (hα1 : α < 1)
    (hz₁ : 0 ≤ z₁) (hZ : 0 ≤ Z)
    {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hX : X ∈ classUJ Λ F t₀ δ)
    (hκ : LowerOrderSizeBound Λ k (deltaJ t₀ δ)
      (fun p => Real.exp (X.2.1 p)) X.1 X.2.2 (loc4R t₀ δ X.1))
    (hz : levelOneSize α (deltaJ t₀ δ) X ≤ ENNReal.ofReal z₁)
    (hz2 : levelTwoSize α (deltaJ t₀ δ) X ≤ ENNReal.ofReal Z) :
    ∀ j : Bool, zNorm α (deltaJ t₀ δ) (pd (deltaJ t₀ δ) j (scalarSource t₀ δ X)) ≤
      ENNReal.ofReal (2*(mt2Ell k z₁)^3+4*(mt2Ell k z₁)^2*(topTripleNorm 2 (deltaJ t₀ δ) X+3*Z)) := by
  let D := deltaJ t₀ δ
  let l := mt2Ell k z₁
  let T := topTripleNorm 2 D X
  have hk := hκ.1
  have hk0 : 0 ≤ k := by linarith
  have hl : 0 ≤ l := by dsimp [l,mt2Ell]; positivity
  have hT : 0 ≤ T := topTripleNorm_nonneg _ _ _
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  have hc := isCompact_deltaJ t₀ δ
  have hcl := subset_closure_interior_deltaJ t₀ hδ
  obtain ⟨hR,_hfac,hRp⟩ := ctxRepr_radiusFactor hδ hX
  have nQ := (ctxMt2_qExp_lowerFactors hδ hδ1 hα hα1 hz₁ hX hκ).1
  have nQj := ctxMt2_quotientFirst_lowerFactors hδ hδ1 hα hα1 hz₁ hX hκ hz
  have nR := (ctxMt2_avgRadius_lowerFactors hδ hδ1 hα hα1 hz₁ hX hκ hz).2
  have nφ := (ctxMt2_scalarLapse_lowerFactors hz₁ hκ hz).1
  have nφ2 := (ctxMt2_topScalarLapse hδ hZ hX hz2).2
  have hrT : fieldOrderNorm 3 D X.1 ≤ T := by
    dsimp [T,topTripleNorm]
    linarith [fieldOrderNorm_nonneg 2 D X.2.1,fieldOrderNorm_nonneg 2 D X.2.2]
  have hr3 : ∀ i j k : Bool, ∀ p ∈ D, |pd D i (pd D j (pd D k X.1)) p| ≤ T := by
    intro i j k p hp
    exact (abs_foldr_pd_le_orderNorm hc hu hcl hX.1 [i,j,k] rfl hp).trans hrT
  have hrZ : zTop 3 α D X.1 ≤ ENNReal.ofReal Z :=
    zTop_three_le_weightedSize.trans ((le_self_add.trans le_self_add).trans hz2)
  have nR2 := avgRadius_second_zNorm hδ hα hT hZ hX.1 hr3 hrZ
  intro j
  exact scalarSource_partial_zNorm_of_factors hδ hR hX.2.2.1
    (fun p hp => (hRp p hp).ne') hl (by positivity : 0 ≤ T+3*Z) j nQ (nQj j).2 nR nφ
    (nR2 j) (nφ2 j)

end CriticalCollapse.Znorm186
