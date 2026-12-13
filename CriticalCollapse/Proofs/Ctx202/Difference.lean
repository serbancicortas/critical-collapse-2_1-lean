module

public import CriticalCollapse.Proofs.Ctx202.Trace
public import CriticalCollapse.Proofs.GtMisc.Lipschitz
public import CriticalCollapse.Proofs.Znorm195.TopSupMT2

@[expose] public section
namespace CriticalCollapse.Ctx202
open Set ZClass ReadyD179 Znorm186 Znorm195 Loc4 Loc4b Flat Abel GtCt14 SmallSet2
open CtxSmall CtxSmall2 CtxSmall3 GtMisc
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node CTX-X1: the source lower-order
pointwise carrier implies the landed GT-CT-14L carrier, with no constant loss. -/
theorem lower_order_bridge {Λ t₀ δ k : ℝ} {F : ℝ → ℝ} {X : Triple}
    (hδ : 0 < δ) (hX : X ∈ classUJ Λ F t₀ δ)
    (hκ : LowerOrderSizeBound Λ k (deltaJ t₀ δ)
      (fun p => Real.exp (X.2.1 p)) X.1 X.2.2 (loc4R t₀ δ X.1)) :
    LowerOrderBounds Λ t₀ δ k X := by
  have hk0 : 0 ≤ k := by linarith [hκ.1]
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  have first {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (deltaJ t₀ δ))
      (hb : ∀ j : Bool, ∀ p ∈ deltaJ t₀ δ, |pd (deltaJ t₀ δ) j g p| ≤ k) :
      fieldOrderNorm 1 (deltaJ t₀ δ) g ≤ k := by
    apply orderNorm_le_of_words hu hg hk0
    intro w hw p hp
    obtain ⟨j,rfl⟩ := List.length_eq_one_iff.mp hw
    cases j
    · exact hb false p hp
    · exact hb true p hp
  have second {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (deltaJ t₀ δ))
      (hb : ∀ i j : Bool, ∀ p ∈ deltaJ t₀ δ, |pd (deltaJ t₀ δ) i (pd (deltaJ t₀ δ) j g) p| ≤ k) :
      fieldOrderNorm 2 (deltaJ t₀ δ) g ≤ k := by
    apply orderNorm_le_of_words hu hg hk0
    intro w hw p hp
    cases w with
    | nil => simp at hw
    | cons i w =>
      cases w with
      | nil => simp at hw
      | cons j w =>
        have he : w = [] := by simpa using hw
        subst w
        cases i <;> cases j
        · exact hb false false p hp
        · exact hb true false p hp
        · exact hb false true p hp
        · exact hb true true p hp
  refine ⟨hκ.1,hκ.2.1,first (hX.1.of_le (by norm_num)) hκ.2.2.2.2.1,
    second (hX.1.of_le (by norm_num)) hκ.2.2.2.2.2.1,?_,?_,
    first (hX.2.2.1.of_le (by norm_num)) hκ.2.2.2.2.2.2.2.1,
    hκ.2.2.2.2.2.2.2.2.1,?_,?_⟩
  · simpa only [Real.log_exp] using hκ.2.2.1
  · apply first (hX.2.1.of_le (by norm_num))
    simpa only [Real.log_exp] using hκ.2.2.2.2.2.2.1
  · intro p hp
    exact ⟨hκ.2.2.2.2.2.2.2.2.2 true p hp,hκ.2.2.2.2.2.2.2.2.2 false p hp⟩
  · simpa only [Real.log_exp] using hκ.2.2.2.1

/-- Graph node CTX-X1(a): the exact two
low-order difference estimates under the node threshold and its source
lower-order hypotheses. The Holder clauses (b),(c) are separate obligations. -/
theorem ctxX1_a {Λ α t₀ δ k : ℝ} {F G : ℝ → ℝ} {X Y : Triple}
    (hδ : 0 < δ)
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀+δ)))
    (hG : ContDiffOn ℝ 2 G (Icc t₀ (t₀+δ)))
    (hX : X ∈ classUJ Λ F t₀ δ) (hY : Y ∈ classUJ Λ G t₀ δ)
    (hbX : LowerOrderSizeBound Λ k (deltaJ t₀ δ)
      (fun p => Real.exp (X.2.1 p)) X.1 X.2.2 (loc4R t₀ δ X.1))
    (hbY : LowerOrderSizeBound Λ k (deltaJ t₀ δ)
      (fun p => Real.exp (Y.2.1 p)) Y.1 Y.2.2 (loc4R t₀ δ Y.1))
    (hw : δ ≤ deltaX1 k (4*k+(levelOneSize α (deltaJ t₀ δ) X).toReal+
      (levelOneSize α (deltaJ t₀ δ) Y).toReal) (α-1/2)) :
    lambdaLow (deltaJ t₀ δ) (fun p => X.1 p-Y.1 p)
      (fun p => X.2.1 p-Y.2.1 p) (fun p => X.2.2 p-Y.2.2 p) ≤
        2*traceDerivativeSize t₀ δ (fun t => F t-G t) ∧
    fieldOrderNorm 2 (deltaJ t₀ δ) (fun p => X.1 p-Y.1 p) ≤
      28*k^4*δ*traceDerivativeSize t₀ δ (fun t => F t-G t) := by
  exact gtCt14L hδ hw hF hG hX hY
    (lower_order_bridge hδ hX hbX) (lower_order_bridge hδ hY hbY)

end CriticalCollapse.Ctx202
