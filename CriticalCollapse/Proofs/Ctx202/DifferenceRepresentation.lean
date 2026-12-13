module

public import CriticalCollapse.Proofs.Ctx202.MetricSources
public import CriticalCollapse.Proofs.Ctx202.DifferenceData

@[expose] public section
namespace CriticalCollapse.Ctx202
open Set ZClass ReadyD179 Znorm186 Znorm195 Loc4 Loc4b Flat Abel GtCt14 SmallSet2
open CtxSmall CtxSmall2 CtxSmall3 GtMisc DoubleNull Loc4Tame157 SideS2
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node CTX-X1: the REP/DS radius
estimate also applies without the affine rho term in a difference. -/
theorem radius_second_plain_semi {t₀ δ α : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hα : 1/2 < α) (hα1 : α < 1) {H : ℝ × ℝ → ℝ}
    (hH : ContDiffOn ℝ 1 H (deltaJ t₀ δ))
    (hfin : zNorm α (deltaJ t₀ δ) (partialV (deltaJ t₀ δ) H) < ⊤) :
    c3xWeightedDerivativeSize 2 α (deltaJ t₀ δ) (sideD H) ≤
      zSemi α (deltaJ t₀ δ) H+ENNReal.ofReal (9*δ^(1-(α-1/2)))*
        zNorm α (deltaJ t₀ δ) (partialV (deltaJ t₀ δ) H) := by
  have hb := radius_second_semi hδ hδ1 hα hα1 hH hfin
  have hr : ContDiffOn ℝ 1 (sideD H) (deltaJ t₀ δ) :=
    ((loc4D_regularityAndWave hδ (m := 2) (by norm_num) hH).1).of_le (by norm_num)
  apply weighted_two_le
  intro i j
  rw [← C3Ab3Full.zSemi_congr (shift_two hδ hr i j)]
  exact (ctxL1_secondSemi_le_size i j).trans hb

/-- Graph node CTX-X1: the exact scalar
representation for two independent centre traces. -/
theorem ctxX1_scalar_representation {Λ t₀ δ : ℝ} {F G : ℝ → ℝ} {X Y : Triple}
    (hδ : 0 < δ) (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀+δ)))
    (hG : ContDiffOn ℝ 2 G (Icc t₀ (t₀+δ)))
    (hX : X ∈ classUJ Λ F t₀ δ) (hY : Y ∈ classUJ Λ G t₀ δ) :
    EqOn (fun p => X.2.2 p-Y.2.2 p)
      (fun p => centreA (fun t => F t-G t) p+
        sideS (fun q => scalarSource t₀ δ X q-scalarSource t₀ δ Y q) p) (deltaJ t₀ δ) := by
  have hlinS := S0R.sideS_sub (ctxRepr_scalarEquation hδ hX).1.continuousOn
    (ctxRepr_scalarEquation hδ hY).1.continuousOn
  have hlinA := gtCt14L_abelSub hF.continuousOn hG.continuousOn
  intro p hp
  have hx := (ctxRepr hδ hX).2.2 hp
  have hy := (ctxRepr hδ hY).2.2 hp
  have ha := hlinA hp
  have hs := hlinS hp
  dsimp only [centreA] at hx hy ha hs ⊢
  linarith only [hx,hy,ha,hs]

/-- Graph node CTX-X1: the complete
pre-absorption representation estimate, with the source coefficient 8000.
Every nonlinear source estimate and every finiteness fact is discharged. -/
theorem ctxX1_representation_estimate {Λ α t₀ δ k : ℝ} {F G : ℝ → ℝ} {X Y : Triple}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hα : 1/2 < α) (hα1 : α < 1)
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀+δ))) (hG : ContDiffOn ℝ 2 G (Icc t₀ (t₀+δ)))
    (hX : X ∈ classUJ Λ F t₀ δ) (hY : Y ∈ classUJ Λ G t₀ δ)
    (hbX : LowerOrderSizeBound Λ k (deltaJ t₀ δ)
      (fun p => Real.exp (X.2.1 p)) X.1 X.2.2 (loc4R t₀ δ X.1))
    (hbY : LowerOrderSizeBound Λ k (deltaJ t₀ δ)
      (fun p => Real.exp (Y.2.1 p)) Y.1 Y.2.2 (loc4R t₀ δ Y.1)) :
    let D := deltaJ t₀ δ
    let l := ellOne k α D X Y
    let L := lambdaLow D (deltaTriple X Y).1 (deltaTriple X Y).2.1 (deltaTriple X Y).2.2
    let Z := (levelOneSize α D (deltaTriple X Y)).toReal
    levelOneSize α D (deltaTriple X Y) ≤
      ENNReal.ofReal (cA α)*holderSemi1 (α-1/2) (Icc t₀ (t₀+δ))
        (iteratedDerivWithin 1 (fun t => F t-G t) (Icc t₀ (t₀+δ)))+
      ENNReal.ofReal (8000*k^4*l^2*δ^(1-(α-1/2))*(L+Z)) := by
  dsimp only
  let D := deltaJ t₀ δ
  let l := ellOne k α D X Y
  let L := lambdaLow D (deltaTriple X Y).1 (deltaTriple X Y).2.1 (deltaTriple X Y).2.2
  let Z := (levelOneSize α D (deltaTriple X Y)).toReal
  let B := L+Z
  let d := δ^(1-(α-1/2))
  let H := fun p => radiusSource Λ X p-radiusSource Λ Y p
  let W := fun p => lapseSource Λ t₀ δ X p-lapseSource Λ t₀ δ Y p
  let N := fun p => scalarSource t₀ δ X p-scalarSource t₀ δ Y p
  let A := ENNReal.ofReal (cA α)*holderSemi1 (α-1/2) (Icc t₀ (t₀+δ))
    (iteratedDerivWithin 1 (fun t => F t-G t) (Icc t₀ (t₀+δ)))
  have hk := hbX.1
  have hk0 : 0 ≤ k := by linarith
  have hL0 := gtCt14L_nonneg D (deltaTriple X Y).1 (deltaTriple X Y).2.1 (deltaTriple X Y).2.2
  have hZ0 : 0 ≤ Z := ENNReal.toReal_nonneg
  have hB0 : 0 ≤ B := add_nonneg hL0 hZ0
  have hd : 0 ≤ d := Real.rpow_nonneg hδ.le _
  have hl : 4*k ≤ l := by
    dsimp [l,ellOne]
    linarith [ENNReal.toReal_nonneg (a := levelOneSize α D X),ENNReal.toReal_nonneg (a := levelOneSize α D Y)]
  have hl1 : 1 ≤ l := by linarith
  have hl0 : 0 ≤ l := by linarith
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  have nN : zNorm α D N ≤ ENNReal.ofReal (400*k^2*l^2*B) :=
    ctxX1_scalarSource_difference hδ hδ1 hα hα1 hX hY hbX hbY
  have nW : zNorm α D W ≤ ENNReal.ofReal (40*k^3*l*B) :=
    ctxX1_lapseSource_difference hδ hδ1 hα hα1 hX hY hbX hbY
  have nR : zNorm α D (partialV D H) ≤ ENNReal.ofReal (400*k^4*l*B) :=
    ctxX1_radiusSource_first_difference hδ hδ1 hα hα1 hX hY hbX hbY false
  have sR : zSemi α D H ≤ ENNReal.ofReal (30*k^4*d*L) :=
    ctxX1_radiusSource_semi_difference hδ hδ1 hα hα1 hX hY hbX hbY
  have hN : ContinuousOn N D := ((ctxRepr_scalarEquation hδ hX).1.sub (ctxRepr_scalarEquation hδ hY).1).continuousOn
  have hW : ContDiffOn ℝ 1 W D :=
    (gtCt14L_lapseSource_regular hδ hX).sub (gtCt14L_lapseSource_regular hδ hY)
  have hR : ContDiffOn ℝ 1 H D := (gtCt14L_radiusSource_regular hX).sub (gtCt14L_radiusSource_regular hY)
  obtain ⟨rRep,wRep⟩ := gtCt14L_metricRepresentation hδ hX hY
  have φRep := ctxX1_scalar_representation hδ hF hG hX hY
  have rB := radius_second_plain_semi hδ hδ1 hα hα1 hR (lt_of_le_of_lt nR ENNReal.ofReal_lt_top)
  rw [← weighted_size_congr rRep 2 α] at rB
  have wB := operator_first_semi hδ hδ1 hα hα1 false hW.continuousOn
    (lt_of_le_of_lt nW ENNReal.ofReal_lt_top)
  change c3xWeightedDerivativeSize 1 α D (sideD W) ≤ _ at wB
  rw [← weighted_size_congr wRep 1 α] at wB
  have sB := operator_first_semi hδ hδ1 hα hα1 true hN
    (lt_of_le_of_lt nN ENNReal.ofReal_lt_top)
  change c3xWeightedDerivativeSize 1 α D (sideS N) ≤ _ at sB
  have hFG := hF.sub hG
  have hFH := (first_holder_of_c2 hδ hδ1 hα hα1 hFG).2
  have hA := (centreA_props hδ hFG).1.of_le (show (1:WithTop ℕ∞) ≤ 2 by norm_num)
  have hS := (gtCtS3a_oneDerivative hN).1
  have φB : c3xWeightedDerivativeSize 1 α D (fun p => X.2.2 p-Y.2.2 p) ≤
      A+ENNReal.ofReal (9*d)*zNorm α D N := by
    rw [weighted_size_congr φRep 1 α]
    apply weighted_one_le
    intro j
    have he := GC3.pd_add hu (hA.differentiableOn one_ne_zero) (hS.differentiableOn one_ne_zero) j
    change zSemi α D (pd D j (fun p => centreA (fun t => F t-G t) p+sideS N p)) ≤ _
    change EqOn (pd D j (fun p => centreA (fun t => F t-G t) p+sideS N p))
      (fun p => pd D j (centreA (fun t => F t-G t)) p+pd D j (sideS N) p) D at he
    rw [C3Ab3Full.zSemi_congr he]
    refine (zSemi_add_le α D _ _).trans (add_le_add ?_ ((ctxL1_firstSemi_le_size j).trans sB))
    have ha := centreA_word_zSemi hδ hα hα1 (show 1 ≤ 3 by omega)
      (hFG.of_le (by norm_num)) hFH [j] rfl
    cases j <;> exact ha
  change c3xWeightedDerivativeSize 2 α D _+c3xWeightedDerivativeSize 1 α D _+
    c3xWeightedDerivativeSize 1 α D _ ≤ _
  refine (add_le_add (add_le_add rB wB) φB).trans ?_
  refine (add_le_add (add_le_add (add_le_add sR (mul_le_mul' le_rfl nR))
    (mul_le_mul' le_rfl nW)) (add_le_add le_rfl (mul_le_mul' le_rfl nN))).trans ?_
  have heq : (ENNReal.ofReal (30*k^4*d*L)+ENNReal.ofReal (9*d)*ENNReal.ofReal (400*k^4*l*B))+
      ENNReal.ofReal (9*d)*ENNReal.ofReal (40*k^3*l*B)+
      (A+ENNReal.ofReal (9*d)*ENNReal.ofReal (400*k^2*l^2*B)) =
      A+ENNReal.ofReal (30*k^4*d*L+9*d*(400*k^4*l*B)+9*d*(40*k^3*l*B)+9*d*(400*k^2*l^2*B)) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity)]
    simp only [ENNReal.ofReal_mul (by positivity : 0 ≤ 9*d)]
    ring
  rw [heq]
  apply add_le_add le_rfl
  apply ENNReal.ofReal_le_ofReal
  have hLB : L ≤ B := by dsimp [B]; linarith
  have hl12 : l ≤ l^2 := by nlinarith [sq_nonneg (l-1)]
  have hl2 : 1 ≤ l^2 := by nlinarith
  have hk24 : k^2 ≤ k^4 := pow_le_pow_right₀ hk (by norm_num)
  have hk34 : k^3 ≤ k^4 := pow_le_pow_right₀ hk (by norm_num)
  have h1 : k^4*d*L ≤ k^4*l^2*d*B := by
    calc k^4*d*L ≤ k^4*d*B := by gcongr
      _ ≤ k^4*l^2*d*B := by nlinarith [mul_nonneg (by positivity : 0 ≤ k^4*d*B) (by linarith : 0 ≤ l^2-1)]
  have h2 : d*(k^4*l*B) ≤ k^4*l^2*d*B := by nlinarith [mul_le_mul_of_nonneg_left hl12 (by positivity : 0 ≤ k^4*d*B)]
  have h3 : d*(k^3*l*B) ≤ k^4*l^2*d*B := by
    have hh := mul_le_mul_of_nonneg_right hk34 (by positivity : 0 ≤ d*l*B)
    nlinarith
  have h4 : d*(k^2*l^2*B) ≤ k^4*l^2*d*B := by
    nlinarith [mul_le_mul_of_nonneg_right hk24 (by positivity : 0 ≤ d*l^2*B)]
  dsimp only [D,l,L,Z,B,d,A] at *
  nlinarith [mul_nonneg (by positivity : 0 ≤ k^4*l^2*d) hB0]

end CriticalCollapse.Ctx202
