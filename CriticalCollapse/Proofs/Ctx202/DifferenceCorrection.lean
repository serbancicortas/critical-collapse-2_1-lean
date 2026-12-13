module

public import CriticalCollapse.Proofs.Ctx202.DifferenceSources

@[expose] public section
namespace CriticalCollapse.Ctx202
open Set ZClass ReadyD179 Znorm186 Znorm195 Loc4 Loc4b Flat Abel GtCt14 SmallSet2
open CtxSmall CtxSmall2 CtxSmall3 GtMisc DoubleNull DsS3 SideS SideS2
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node CTX-X1(c): exact first-jet size
is invariant under equality on its within-domain set. -/
theorem c1Semi_congr {D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ} (he : EqOn f g D) :
    c1Semi D f = c1Semi D g := by
  unfold c1Semi
  refine iSup_congr fun p => iSup_congr fun hp => ?_
  rw [fderivWithin_congr' he hp]

/-- Graph node CTX-X1(c): the actual scalar
correction difference satisfies the source 3700 coefficient before the
final data-norm substitution. -/
theorem ctxX1_correction_pre {Λ α t₀ δ k : ℝ} {F G : ℝ → ℝ} {X Y : Triple}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hα : 1/2 < α) (hα1 : α < 1)
    (hX : X ∈ classUJ Λ F t₀ δ) (hY : Y ∈ classUJ Λ G t₀ δ)
    (hbX : LowerOrderSizeBound Λ k (deltaJ t₀ δ)
      (fun p => Real.exp (X.2.1 p)) X.1 X.2.2 (loc4R t₀ δ X.1))
    (hbY : LowerOrderSizeBound Λ k (deltaJ t₀ δ)
      (fun p => Real.exp (Y.2.1 p)) Y.1 Y.2.2 (loc4R t₀ δ Y.1)) :
    let D := deltaJ t₀ δ
    let l := ellOne k α D X Y
    let L := lambdaLow D (deltaTriple X Y).1 (deltaTriple X Y).2.1 (deltaTriple X Y).2.2
    let Z := (levelOneSize α D (deltaTriple X Y)).toReal
    let S := fun p => sideS (scalarSource t₀ δ X) p-sideS (scalarSource t₀ δ Y) p
    ZClass.supNorm D S+c1Semi D S+c3xWeightedDerivativeSize 1 α D S ≤
      ENNReal.ofReal (3700*k^4*l^2*δ^(1-(α-1/2))*(L+Z)) := by
  dsimp only
  let D := deltaJ t₀ δ
  let l := ellOne k α D X Y
  let L := lambdaLow D (deltaTriple X Y).1 (deltaTriple X Y).2.1 (deltaTriple X Y).2.2
  let Z := (levelOneSize α D (deltaTriple X Y)).toReal
  let B := L+Z
  let d := δ^(1-(α-1/2))
  let N := fun p => scalarSource t₀ δ X p-scalarSource t₀ δ Y p
  let C := 4*k^4*L
  have hk := hbX.1
  have hk0 : 0 ≤ k := by linarith
  have hL0 := gtCt14L_nonneg D (deltaTriple X Y).1 (deltaTriple X Y).2.1 (deltaTriple X Y).2.2
  have hZ0 : 0 ≤ Z := ENNReal.toReal_nonneg
  have hB0 : 0 ≤ B := add_nonneg hL0 hZ0
  have hC0 : 0 ≤ C := by dsimp [C]; positivity
  have hd : 0 ≤ d := Real.rpow_nonneg hδ.le _
  have hl : 4*k ≤ l := by
    dsimp [l,ellOne]
    linarith [ENNReal.toReal_nonneg (a := levelOneSize α D X),ENNReal.toReal_nonneg (a := levelOneSize α D Y)]
  have hl1 : 1 ≤ l := by linarith
  have hN := ((ctxRepr_scalarEquation hδ hX).1.sub (ctxRepr_scalarEquation hδ hY).1).continuousOn
  have hNZ : zNorm α D N ≤ ENNReal.ofReal (400*k^2*l^2*B) :=
    ctxX1_scalarSource_difference hδ hδ1 hα hα1 hX hY hbX hbY
  have hsource := gtCt14L_sourceBounds hδ hδ1 hX hY
    (lower_order_bridge hδ hX hbX) (lower_order_bridge hδ hY hbY)
  have hN0 : ∀ p ∈ D, |N p| ≤ C := fun p hp => (hsource p hp).1
  have hS0 : ZClass.supNorm D (sideS N) ≤ ENNReal.ofReal (δ*C) := by
    apply supNorm_le_ofReal
    intro p hp
    have h := abs_sideS_le_triangle hN hN0 p hp
    have hρ : 0 ≤ p.1 ∧ p.1 ≤ δ/2 := ⟨hp.1,hp.2.1⟩
    have hρ2 : p.1^2 ≤ δ^2/4 := by nlinarith [hρ.1,hρ.2]
    have hδ2 : δ^2 ≤ δ := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hρ2 hC0,mul_le_mul_of_nonneg_right hδ2 hC0]
  have hSfirst (j : Bool) : ZClass.supNorm D (pd D j (sideS N)) ≤ ENNReal.ofReal (δ*C) := by
    have h := (c3xDS hδ hδ1 hα hα1 true j hN
      (lt_of_le_of_lt le_add_self (lt_of_le_of_lt hNZ ENNReal.ofReal_lt_top))).1
    have h' : ZClass.supNorm D (pd D j (sideS N)) ≤
        ENNReal.ofReal ((2/3)*δ)*ZClass.supNorm D N := by cases j <;> exact h
    refine h'.trans ((mul_le_mul' le_rfl (supNorm_le_ofReal hN0)).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg hδ.le hC0])
  have hS1 : c1Semi D (sideS N) ≤ ENNReal.ofReal (δ*C) := by
    apply ctxL1_c1Semi_le
    intro j p hp
    have hb : ENNReal.ofReal |pd D j (sideS N) p| ≤ ENNReal.ofReal (δ*C) :=
      (le_iSup₂_of_le p hp le_rfl).trans (hSfirst j)
    have hreal := (ENNReal.ofReal_le_iff_le_toReal ENNReal.ofReal_ne_top).mp hb
    simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ δ*C)] using hreal
  have hSS := operator_first_semi hδ hδ1 hα hα1 true hN
    (lt_of_le_of_lt hNZ ENNReal.ofReal_lt_top)
  change c3xWeightedDerivativeSize 1 α D (sideS N) ≤ _ at hSS
  have hlin := S0R.sideS_sub (ctxRepr_scalarEquation hδ hX).1.continuousOn
    (ctxRepr_scalarEquation hδ hY).1.continuousOn
  change EqOn (sideS N)
    (fun p => sideS (scalarSource t₀ δ X) p-sideS (scalarSource t₀ δ Y) p) D at hlin
  rw [← supNorm_congr hlin,← c1Semi_congr hlin,← weighted_size_congr hlin 1 α]
  refine (add_le_add (add_le_add hS0 hS1) (hSS.trans (mul_le_mul' le_rfl hNZ))).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hδpow : δ ≤ d := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hδ hδ1
      (show 1-(α-1/2) ≤ 1 by linarith)
  have hLB : L ≤ B := by dsimp [B]; linarith
  have hl2 : 1 ≤ l^2 := by nlinarith
  have hk24 : k^2 ≤ k^4 := pow_le_pow_right₀ hk (by norm_num)
  have h1 : δ*C ≤ 4*k^4*l^2*d*B := by
    dsimp [C]
    have ha := mul_le_mul_of_nonneg_right hδpow (by positivity : 0 ≤ 4*k^4*L)
    have hb := mul_le_mul_of_nonneg_left hLB (by positivity : 0 ≤ 4*k^4*d)
    have hc := mul_nonneg (by positivity : 0 ≤ 4*k^4*d*B) (by linarith : 0 ≤ l^2-1)
    nlinarith
  have h2 := mul_le_mul_of_nonneg_right hk24 (by positivity : 0 ≤ 3600*l^2*d*B)
  dsimp only [D,l,L,Z,B,d,C] at *
  nlinarith [mul_nonneg (by positivity : 0 ≤ k^4*l^2*d) hB0]

end CriticalCollapse.Ctx202
