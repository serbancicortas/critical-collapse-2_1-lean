module

public import CriticalCollapse.Proofs.Ctx202.MainDifference
public import CriticalCollapse.Proofs.Ctx202.OneNorms

@[expose] public section
namespace CriticalCollapse.Tr215
open Set ZClass ReadyD179 Znorm186 Znorm195 Loc4 Loc4b Flat Abel GtCt14 SmallSet2
open CtxSmall CtxSmall2 CtxSmall3 GtMisc DoubleNull YClass GAb1 Ctx202
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node GT-CT-TR1: the difference of the
actual vertex-cone corrections belongs to the source Y1 class. -/
theorem gtCtTr1_mem {Λ α t₀ δ : ℝ} {F G : ℝ → ℝ} {X Y : Triple}
    (hδ : 0 < δ) (hα : 1/2 < α) (hα1 : α < 1)
    (hX : X ∈ classUJ Λ F t₀ δ) (hY : Y ∈ classUJ Λ G t₀ δ) :
    MemY1 α δ (fun x =>
      outgoingTraceData (sideS (scalarSource t₀ δ X)) t₀ x -
      outgoingTraceData (sideS (scalarSource t₀ δ Y)) t₀ x) := by
  have hreg := (SideS3.gtCtS0_C2 hδ (ctxRepr_scalarEquation hδ hX).1).sub
    (SideS3.gtCtS0_C2 hδ (ctxRepr_scalarEquation hδ hY).1)
  exact trace_mem_one hα hα1 hδ hreg

/-- Graph node GT-CT-TR1: the difference of the
actual vertex-cone corrections satisfies the source Y1 sum-norm estimate,
with C_X1 = 3700 (2 C_A + 4) k^4 ell1^2. All regularity and finiteness
needed for the trace restriction follow from the two U_J solutions. -/
theorem gtCtTr1 {Λ α t₀ δ k : ℝ} {F G : ℝ → ℝ} {X Y : Triple}
    (hΛ : Λ < 0) (hδ : 0 < δ) (hα : 1/2 < α) (hα1 : α < 1)
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀+δ))) (hG : ContDiffOn ℝ 2 G (Icc t₀ (t₀+δ)))
    (hX : X ∈ classUJ Λ F t₀ δ) (hY : Y ∈ classUJ Λ G t₀ δ)
    (hbX : LowerOrderSizeBound Λ k (deltaJ t₀ δ)
      (fun p => Real.exp (X.2.1 p)) X.1 X.2.2 (loc4R t₀ δ X.1))
    (hbY : LowerOrderSizeBound Λ k (deltaJ t₀ δ)
      (fun p => Real.exp (Y.2.1 p)) Y.1 Y.2.2 (loc4R t₀ δ Y.1))
    (hw : δ ≤ deltaX1 k (ellOne k α (deltaJ t₀ δ) X Y) (α-1/2)) :
    sourceY1Norm α δ (fun x =>
      outgoingTraceData (sideS (scalarSource t₀ δ X)) t₀ x -
      outgoingTraceData (sideS (scalarSource t₀ δ Y)) t₀ x) ≤
      2 * (3700*(2*cA α+4)*k^4*(ellOne k α (deltaJ t₀ δ) X Y)^2) *
        δ^(1-(α-1/2)) *
        sourceC1HolderNorm (α-1/2) δ (fun x => F (t₀+x)-G (t₀+x)) := by
  let S := fun p => sideS (scalarSource t₀ δ X) p-sideS (scalarSource t₀ δ Y) p
  let B := 3700*(2*cA α+4)*k^4*(ellOne k α (deltaJ t₀ δ) X Y)^2 *
    δ^(1-(α-1/2))*sourceC1HolderNorm (α-1/2) δ (fun x => F (t₀+x)-G (t₀+x))
  have hB : 0 ≤ B := by
    dsimp [B]
    have hCA : 0 ≤ cA α := by unfold cA; positivity
    have hN : 0 ≤ sourceC1HolderNorm (α-1/2) δ (fun x => F (t₀+x)-G (t₀+x)) := by
      unfold sourceC1HolderNorm sourceC1Norm
      exact add_nonneg (add_nonneg YClass.supNorm_nonneg
        YClass.supNorm_nonneg) (Real.sSup_nonneg (by
          rintro z ⟨x, hx, y, hy, hxy, rfl⟩
          positivity))
    positivity
  have hreg : ContDiffOn ℝ 1 S (deltaJ t₀ δ) :=
    (SideS2.gtCtS3a_oneDerivative (ctxRepr_scalarEquation hδ hX).1.continuousOn).1.sub
      (SideS2.gtCtS3a_oneDerivative (ctxRepr_scalarEquation hδ hY).1.continuousOn).1
  have hb := (ctxX1 hΛ hδ hα hα1 hF hG hX hY hbX hbY hw).2.2
  rw [weightedSize_eq_zTop] at hb
  have ht := trace_one_bound hα hδ hB hreg hb
  change sourceY1Norm α δ (outgoingTraceData S t₀) ≤ _
  convert ht using 1
  dsimp [B]
  ring

end CriticalCollapse.Tr215
