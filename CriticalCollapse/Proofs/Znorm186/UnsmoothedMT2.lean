module

public import CriticalCollapse.Proofs.Znorm186.MetricAbsMT2
public import CriticalCollapse.Proofs.Znorm186.ScalarAbsMT2

@[expose] public section
namespace CriticalCollapse.Znorm186
open Set ZClass ReadyD179 CtxSmall3 CtxSmall CtxSmall2 SmallSet2 Loc4 Loc4b Flat GtCt14
open Loc4Tame157
open scoped ENNReal

/-- Graph node CTX-MT2: all unsmoothed
source seminorms have the stated width gain and affine dependence on T.
The pointwise source derivative bounds are discharged from the actual solution. -/
theorem ctxMt2_unsmoothed {Λ t₀ δ α k : ℝ} {F : ℝ → ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hα : 1/2 < α) (hα1 : α < 1)
    {X : Triple} (hX : X ∈ classUJ Λ F t₀ δ)
    (hκ : LowerOrderSizeBound Λ k (deltaJ t₀ δ)
      (fun p => Real.exp (X.2.1 p)) X.1 X.2.2 (loc4R t₀ δ X.1)) :
    zSemi α (deltaJ t₀ δ) (scalarSource t₀ δ X) ≤
      ENNReal.ofReal (3*δ^(1-(α-1/2))*(2*k^3+2*k^2*topTripleNorm 2 (deltaJ t₀ δ) X)) ∧
    zSemi α (deltaJ t₀ δ) (lapseSource Λ t₀ δ X) ≤
      ENNReal.ofReal (3*δ^(1-(α-1/2))*(4*k*topTripleNorm 2 (deltaJ t₀ δ) X+2*k^3)) ∧
    (∀ j : Bool, zSemi α (deltaJ t₀ δ) (pd (deltaJ t₀ δ) j (radiusSource Λ X)) ≤
      ENNReal.ofReal (3*δ^(1-(α-1/2))*(2*k^3*topTripleNorm 2 (deltaJ t₀ δ) X+8*k^5))) := by
  let D := deltaJ t₀ δ
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  have hN := (ctxRepr_scalarEquation hδ hX).1
  have hW : ContDiffOn ℝ 1 (lapseSource Λ t₀ δ X) D := by
    have hφv : ContDiffOn ℝ 1 (partialV D X.2.2) D := contDiffOn_dirD hu hX.2.2.1
    have hφu : ContDiffOn ℝ 1 (partialU D X.2.2) D := contDiffOn_dirD (e := (1,0)) hu hX.2.2.1
    exact ((hφv.pow 2).sub (hφu.pow 2)).add (contDiffOn_const.mul (hX.2.1.of_le (by norm_num)).exp)
  have hR : ContDiffOn ℝ 2 (radiusSource Λ X) D :=
    (contDiffOn_const.mul hX.2.1.exp).mul (hX.1.of_le (by norm_num))
  have hbound {g : ℝ × ℝ → ℝ} {B : ℝ} (hg : ContDiffOn ℝ 1 g D)
      (hb : ∀ j : Bool, ∀ p ∈ D, |pd D j g p| ≤ B) :
      zSemi α D g ≤ ENNReal.ofReal (3*δ^(1-(α-1/2))*B) := by
    have hh := (c3xZ1_lipschitz t₀ δ α hδ hδ1 hα hα1 g hg).1
    refine hh.trans ((mul_le_mul' le_rfl (ctxL1_c1Semi_le hb)).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
  refine ⟨hbound hN (ctxMt2_scalarSource_first_abs hδ hX hκ),
    hbound hW (ctxMt2_lapseSource_first_abs hδ hX hκ),?_⟩
  intro j
  exact hbound (GC3.pd_contDiffOn hu hR j) (fun i => ctxMt2_radiusSource_second_abs hδ hδ1 hX hκ i j)

end CriticalCollapse.Znorm186
