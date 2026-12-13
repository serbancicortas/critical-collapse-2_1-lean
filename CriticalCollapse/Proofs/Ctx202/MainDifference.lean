module

public import CriticalCollapse.Proofs.Ctx202.DifferenceRepresentation
public import CriticalCollapse.Proofs.Ctx202.DifferenceCorrection

@[expose] public section
namespace CriticalCollapse.Ctx202
open Set ZClass ReadyD179 Znorm186 Znorm195 Loc4 Loc4b Flat Abel GtCt14 SmallSet2
open CtxSmall CtxSmall2 CtxSmall3 GtMisc DoubleNull Loc4Tame157
open YClass GAb1
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node CTX-X1(b): exact absorption
of the proved representation estimate, with no finiteness assumption. -/
theorem ctxX1_b_real {Λ α t₀ δ k : ℝ} {F G : ℝ → ℝ} {X Y : Triple}
    (hδ : 0 < δ) (hα : 1/2 < α) (hα1 : α < 1)
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀+δ))) (hG : ContDiffOn ℝ 2 G (Icc t₀ (t₀+δ)))
    (hX : X ∈ classUJ Λ F t₀ δ) (hY : Y ∈ classUJ Λ G t₀ δ)
    (hbX : LowerOrderSizeBound Λ k (deltaJ t₀ δ)
      (fun p => Real.exp (X.2.1 p)) X.1 X.2.2 (loc4R t₀ δ X.1))
    (hbY : LowerOrderSizeBound Λ k (deltaJ t₀ δ)
      (fun p => Real.exp (Y.2.1 p)) Y.1 Y.2.2 (loc4R t₀ δ Y.1))
    (hw : δ ≤ deltaX1 k (ellOne k α (deltaJ t₀ δ) X Y) (α-1/2)) :
    (levelOneSize α (deltaJ t₀ δ) (deltaTriple X Y)).toReal ≤
      2*cA α*(holderSemi1 (α-1/2) (Icc t₀ (t₀+δ))
        (iteratedDerivWithin 1 (fun t => F t-G t) (Icc t₀ (t₀+δ)))).toReal+
      2*traceDerivativeSize t₀ δ (fun t => F t-G t) := by
  let D := deltaJ t₀ δ
  let l := ellOne k α D X Y
  let L := lambdaLow D (deltaTriple X Y).1 (deltaTriple X Y).2.1 (deltaTriple X Y).2.2
  let Z := (levelOneSize α D (deltaTriple X Y)).toReal
  let H := holderSemi1 (α-1/2) (Icc t₀ (t₀+δ))
    (iteratedDerivWithin 1 (fun t => F t-G t) (Icc t₀ (t₀+δ)))
  let d := δ^(1-(α-1/2))
  let c := 8000*k^4*l^2
  have hδ1 : δ ≤ 1 := hw.trans (min_le_left _ _)
  have hk := hbX.1
  have hk0 : 0 < k := by linarith
  have hl : 4*k ≤ l := by
    dsimp [l,ellOne]
    linarith [ENNReal.toReal_nonneg (a := levelOneSize α D X),ENNReal.toReal_nonneg (a := levelOneSize α D Y)]
  have hl0 : 0 < l := by linarith
  have hc : 0 < c := by dsimp [c]; positivity
  have hsmall : c*d ≤ 1/2 := by
    apply ctxMt2_threshold_coefficient hc hδ.le (by linarith : α-1/2 < 1)
    convert hw.trans ((min_le_right _ _).trans (min_le_right _ _)) using 1
    dsimp [c,l,D,deltaX1]
    ring
  have hHfin : H ≠ ⊤ := (first_holder_of_c2 hδ hδ1 hα hα1 (hF.sub hG)).2.ne
  have hCA : 0 ≤ cA α := by unfold cA; positivity
  have hL0 := gtCt14L_nonneg D (deltaTriple X Y).1 (deltaTriple X Y).2.1 (deltaTriple X Y).2.2
  have hZ0 : 0 ≤ Z := ENNReal.toReal_nonneg
  have hlow : L ≤ 2*traceDerivativeSize t₀ δ (fun t => F t-G t) :=
    (ctxX1_a hδ hF hG hX hY hbX hbY hw).1
  have hrep := ctxX1_representation_estimate hδ hδ1 hα hα1 hF hG hX hY hbX hbY
  change levelOneSize α D (deltaTriple X Y) ≤ ENNReal.ofReal (cA α)*H+
    ENNReal.ofReal (c*d*(L+Z)) at hrep
  rw [← ENNReal.ofReal_toReal hHfin,← ENNReal.ofReal_mul hCA,
    ← ENNReal.ofReal_add (by positivity) (by positivity)] at hrep
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hrep
  rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ cA α*H.toReal+c*d*(L+Z))] at hr
  have hLsmall := mul_le_mul_of_nonneg_right hsmall hL0
  have hZsmall := mul_le_mul_of_nonneg_right hsmall hZ0
  change Z ≤ _ at hr
  change Z ≤ 2*cA α*H.toReal+2*traceDerivativeSize t₀ δ (fun t => F t-G t)
  nlinarith

/-- Graph node CTX-X1: all source conclusions
(a), (b), (c) in order, with exact displayed constants and source norms.
The threshold uses the actual finite level-one sizes; no additional
analytic or finiteness hypothesis is imposed. -/
theorem ctxX1 {Λ α t₀ δ k : ℝ} {F G : ℝ → ℝ} {X Y : Triple}
    (_hΛ : Λ < 0) (hδ : 0 < δ) (hα : 1/2 < α) (hα1 : α < 1)
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀+δ))) (hG : ContDiffOn ℝ 2 G (Icc t₀ (t₀+δ)))
    (hX : X ∈ classUJ Λ F t₀ δ) (hY : Y ∈ classUJ Λ G t₀ δ)
    (hbX : LowerOrderSizeBound Λ k (deltaJ t₀ δ)
      (fun p => Real.exp (X.2.1 p)) X.1 X.2.2 (loc4R t₀ δ X.1))
    (hbY : LowerOrderSizeBound Λ k (deltaJ t₀ δ)
      (fun p => Real.exp (Y.2.1 p)) Y.1 Y.2.2 (loc4R t₀ δ Y.1))
    (hw : δ ≤ deltaX1 k (ellOne k α (deltaJ t₀ δ) X Y) (α-1/2)) :
    let D := deltaJ t₀ δ
    let l := ellOne k α D X Y
    let L := lambdaLow D (deltaTriple X Y).1 (deltaTriple X Y).2.1 (deltaTriple X Y).2.2
    let H := holderSemi1 (α-1/2) (Icc t₀ (t₀+δ))
      (iteratedDerivWithin 1 (fun t => F t-G t) (Icc t₀ (t₀+δ)))
    let S := fun p => sideS (scalarSource t₀ δ X) p-sideS (scalarSource t₀ δ Y) p
    (L ≤ 2*traceDerivativeSize t₀ δ (fun t => F t-G t) ∧
      fieldOrderNorm 2 D (deltaTriple X Y).1 ≤
        28*k^4*δ*traceDerivativeSize t₀ δ (fun t => F t-G t)) ∧
    (levelOneSize α D (deltaTriple X Y) ≤ ENNReal.ofReal (2*cA α)*H+
      ENNReal.ofReal (2*traceDerivativeSize t₀ δ (fun t => F t-G t))) ∧
    (ZClass.supNorm D S+c1Semi D S+c3xWeightedDerivativeSize 1 α D S ≤
      ENNReal.ofReal (3700*(2*cA α+4)*k^4*l^2*δ^(1-(α-1/2))*
        sourceC1HolderNorm (α-1/2) δ (fun x => F (t₀+x)-G (t₀+x)))) := by
  dsimp only
  let D := deltaJ t₀ δ
  let L := lambdaLow D (deltaTriple X Y).1 (deltaTriple X Y).2.1 (deltaTriple X Y).2.2
  let Z := (levelOneSize α D (deltaTriple X Y)).toReal
  let H := holderSemi1 (α-1/2) (Icc t₀ (t₀+δ))
    (iteratedDerivWithin 1 (fun t => F t-G t) (Icc t₀ (t₀+δ)))
  let N := sourceC1HolderNorm (α-1/2) δ (fun x => F (t₀+x)-G (t₀+x))
  have hδ1 : δ ≤ 1 := hw.trans (min_le_left _ _)
  have ha := ctxX1_a hδ hF hG hX hY hbX hbY hw
  have hb := ctxX1_b_real hδ hα hα1 hF hG hX hY hbX hbY hw
  have hHfin : H ≠ ⊤ := (first_holder_of_c2 hδ hδ1 hα hα1 (hF.sub hG)).2.ne
  have hZfin := ctxX1_delta_finite hα1 hδ hX hY
  have hCA : 0 ≤ cA α := by unfold cA; positivity
  have hE0 := (gtCt14L_traceDerivative_bound hδ ((hF.sub hG).of_le (by norm_num))).1
  refine ⟨ha,?_,?_⟩
  · rw [← ENNReal.ofReal_toReal hZfin.ne]
    refine (ENNReal.ofReal_le_ofReal hb).trans_eq ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity : 0 ≤ 2*cA α),ENNReal.ofReal_toReal hHfin]
  · have hdata := ctxX1_data_norms hδ hδ1 hα hα1 (hF.sub hG)
    have hB : L+Z ≤ (2*cA α+4)*N := by
      have hH := mul_le_mul_of_nonneg_left hdata.2.2 (by positivity : 0 ≤ 2*cA α)
      change Z ≤ 2*cA α*H.toReal+2*traceDerivativeSize t₀ δ (fun t => F t-G t) at hb
      have hE : traceDerivativeSize t₀ δ (fun t => F t-G t) ≤ N := hdata.2.1
      change 2*cA α*H.toReal ≤ 2*cA α*N at hH
      have hlow : L ≤ 2*traceDerivativeSize t₀ δ (fun t => F t-G t) := ha.1
      nlinarith [hlow,hH,hE]
    have hc := ctxX1_correction_pre hδ hδ1 hα hα1 hX hY hbX hbY
    refine hc.trans (ENNReal.ofReal_le_ofReal ?_)
    have hk0 : 0 ≤ k := by linarith [hbX.1]
    have h := mul_le_mul_of_nonneg_left hB
      (by positivity : 0 ≤ 3700*k^4*(ellOne k α D X Y)^2*δ^(1-(α-1/2)))
    convert h using 1
    dsimp [D,N]
    ring

end CriticalCollapse.Ctx202
