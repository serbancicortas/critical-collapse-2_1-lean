module

public import CriticalCollapse.Proofs.Znorm186.UnsmoothedMT2
public import CriticalCollapse.Proofs.Znorm186.RadiusOperator
public import CriticalCollapse.Proofs.Znorm186.WaveOperator
public import CriticalCollapse.Proofs.Znorm186.ScalarOperator
public import CriticalCollapse.Proofs.Znorm186.H2FixedPoint

@[expose] public section
namespace CriticalCollapse.Znorm186
open Set ZClass ReadyD179 CtxSmall3 CtxSmall CtxSmall2 SmallSet2 Loc4 Loc4b Flat Abel GtCt14
open Loc4Tame157
open scoped ENNReal

/-- Graph node CTX-MT2: closing arithmetic
for the three source rows, preserving the affine top dependence. -/
theorem ctxMt2_rows_arithmetic {k l T Z : ℝ} (hk : 0 ≤ k) (hl : 1 ≤ l) (hkl : k ≤ l)
    (hT : 0 ≤ T) (hZ : 0 ≤ Z) :
    (3*(2*k^3*T+8*k^5)+9*(2*k*l^2*(T+3*Z)+8*k*l^4))+
      (3*(4*k*T+2*k^3)+9*(4*l*(T+3*Z)+2*k*l^2))+
      4*(3*(2*k^3+2*k^2*T)+9*(2*l^3+4*l^2*(T+3*Z))) ≤
      220*l^5+300*l^3*T+600*l^3*Z := by
  have hl0 : 0 ≤ l := by linarith
  have hl12 : l ≤ l^2 := by nlinarith [sq_nonneg (l-1)]
  have hl23 : l^2 ≤ l^3 := by nlinarith [mul_nonneg (show 0 ≤ l-1 by linarith) (sq_nonneg l)]
  have hl35 : l^3 ≤ l^5 := by nlinarith [mul_nonneg (pow_nonneg hl0 3) (show 0 ≤ l^2-1 by nlinarith)]
  have ha : (3*(2*k^3*T+8*k^5)+9*(2*k*l^2*(T+3*Z)+8*k*l^4))+
      (3*(4*k*T+2*k^3)+9*(4*l*(T+3*Z)+2*k*l^2))+
      4*(3*(2*k^3+2*k^2*T)+9*(2*l^3+4*l^2*(T+3*Z))) ≤
      (3*(2*l^3*T+8*l^5)+9*(2*l*l^2*(T+3*Z)+8*l*l^4))+
      (3*(4*l*T+2*l^3)+9*(4*l*(T+3*Z)+2*l*l^2))+
      4*(3*(2*l^3+2*l^2*T)+9*(2*l^3+4*l^2*(T+3*Z))) := by gcongr
  have ht : 6*l^3+12*l+24*l^2+18*l^3+36*l+144*l^2 ≤ 300*l^3 := by linarith
  have hz : 54*l^3+108*l+432*l^2 ≤ 600*l^3 := by linarith
  refine ha.trans ?_
  nlinarith [mul_le_mul_of_nonneg_right ht hT,mul_le_mul_of_nonneg_right hz hZ]

/-- Graph node CTX-MT2: the complete actual
REP/DS Holder estimate, with every smoothed and unsmoothed source
bound discharged and no added top-factor hypothesis. -/
theorem ctxMt2_holder_estimate {Λ t₀ δ α k z₁ Z : ℝ} {F : ℝ → ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hα : 1/2 < α) (hα1 : α < 1)
    (hz₁ : 0 ≤ z₁) (hZ : 0 ≤ Z)
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀+δ)))
    (hFH : holderSemi1 (α-1/2) (Icc t₀ (t₀+δ)) (iteratedDerivWithin 2 F (Icc t₀ (t₀+δ))) < ⊤)
    {X : Triple} (hX : X ∈ classUJ Λ F t₀ δ)
    (hκ : LowerOrderSizeBound Λ k (deltaJ t₀ δ)
      (fun p => Real.exp (X.2.1 p)) X.1 X.2.2 (loc4R t₀ δ X.1))
    (hz : levelOneSize α (deltaJ t₀ δ) X ≤ ENNReal.ofReal z₁)
    (hz2 : levelTwoSize α (deltaJ t₀ δ) X ≤ ENNReal.ofReal Z) :
    zTwo α (deltaJ t₀ δ) X ≤ ENNReal.ofReal (cA α*etaJ t₀ δ α 2 F+
      δ^(1-(α-1/2))*(220*mt2Ell k z₁^5+300*mt2Ell k z₁^3*topTripleNorm 2 (deltaJ t₀ δ) X+
        600*mt2Ell k z₁^3*Z)) := by
  let D := deltaJ t₀ δ
  let d := δ^(1-(α-1/2))
  let l := mt2Ell k z₁
  let T := topTripleNorm 2 D X
  have hk := hκ.1
  have hk0 : 0 ≤ k := by linarith
  have hl1 : 1 ≤ l := by dsimp [l,mt2Ell]; nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hk 3]
  have hkl : k ≤ l := by
    have hk3 : k ≤ k^3 := by nlinarith [mul_nonneg (show 0 ≤ k-1 by linarith) (show 0 ≤ k^2+k by positivity)]
    dsimp [l,mt2Ell]
    nlinarith [pow_nonneg hk0 3,mul_nonneg (pow_nonneg hk0 3) hz₁]
  have hd : 0 ≤ d := Real.rpow_nonneg hδ.le _
  have hT : 0 ≤ T := topTripleNorm_nonneg _ _ _
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  have hR : ContDiffOn ℝ 2 (radiusSource Λ X) D :=
    (contDiffOn_const.mul hX.2.1.exp).mul (hX.1.of_le (by norm_num))
  have hW : ContDiffOn ℝ 1 (lapseSource Λ t₀ δ X) D := by
    have hφv : ContDiffOn ℝ 1 (partialV D X.2.2) D := contDiffOn_dirD hu hX.2.2.1
    have hφu : ContDiffOn ℝ 1 (partialU D X.2.2) D := contDiffOn_dirD (e := (1,0)) hu hX.2.2.1
    exact ((hφv.pow 2).sub (hφu.pow 2)).add (contDiffOn_const.mul (hX.2.1.of_le (by norm_num)).exp)
  have hN := (ctxRepr_scalarEquation hδ hX).1
  obtain ⟨sN,sW,sR⟩ := ctxMt2_unsmoothed hδ hδ1 hα hα1 hX hκ
  have nR := ctxMt2_radiusSource_second_zNorm hδ hδ1 hα hα1 hz₁ hZ hX hκ hz hz2
  have nW := ctxMt2_lapseSource_first_zNorm hδ hδ1 hα hα1 hz₁ hZ hX hκ hz hz2 false
  have nN := ctxMt2_scalarSource_first_zNorm hδ hδ1 hα hα1 hz₁ hZ hX hκ hz hz2 false
  have rB := radius_third_semi hδ hδ1 hα hα1 hR (lt_of_le_of_lt nR ENNReal.ofReal_lt_top) sR
  have wB := wave_second_semi hδ hδ1 hα hα1 hW (lt_of_le_of_lt nW ENNReal.ofReal_lt_top)
  have φB := centreA_add_sideS_second hδ hδ1 hα hα1 hF hFH hN
    (lt_of_le_of_lt sN ENNReal.ofReal_lt_top) (lt_of_le_of_lt nN ENNReal.ofReal_lt_top)
  obtain ⟨rRep,wRep,φRep⟩ := ctxRepr hδ hX
  rw [← zTop_congr rRep 3 α] at rB
  rw [← zTop_congr wRep 2 α] at wB
  change EqOn X.2.2 (fun p => centreA F p+sideS (scalarSource t₀ δ X) p) (deltaJ t₀ δ) at φRep
  rw [← zTop_congr φRep 2 α] at φB
  have rC := rB.trans (add_le_add le_rfl (mul_le_mul' le_rfl nR))
  have wC := wB.trans (add_le_add sW (mul_le_mul' le_rfl nW))
  have φC := φB.trans (add_le_add le_rfl (mul_le_mul' le_rfl (add_le_add sN (mul_le_mul' le_rfl nN))))
  have hCA : 0 ≤ cA α := by dsimp [cA]; positivity
  have hη : 0 ≤ etaJ t₀ δ α 2 F := ENNReal.toReal_nonneg
  have hdatum : ENNReal.ofReal (cA α)*holderSemi1 (α-1/2) (Icc t₀ (t₀+δ))
      (iteratedDerivWithin 2 F (Icc t₀ (t₀+δ))) = ENNReal.ofReal (cA α*etaJ t₀ δ α 2 F) := by
    rw [etaJ,ENNReal.ofReal_mul hCA,ENNReal.ofReal_toReal hFH.ne]
  rw [hdatum] at φC
  have hh := add_le_add (add_le_add rC wC) φC
  change zTwo α D X ≤ _ at hh
  simp only [← ENNReal.ofReal_ofNat 4] at hh
  repeat rw [← ENNReal.ofReal_mul (by positivity)] at hh
  repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at hh
  repeat rw [← ENNReal.ofReal_mul (by positivity)] at hh
  repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at hh
  refine hh.trans (ENNReal.ofReal_le_ofReal ?_)
  have ha := ctxMt2_rows_arithmetic hk0 hl1 hkl hT hZ
  dsimp [l,T,d] at *
  nlinarith [mul_le_mul_of_nonneg_left ha hd]

end CriticalCollapse.Znorm186
