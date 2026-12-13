module

public import CriticalCollapse.Proofs.RrChainC.WeightConversion

@[expose] public section
namespace CriticalCollapse.RrChainC

/-- Graph node RR-64-B-W (RR-64-B §4.2): the first-order pointwise
comparisons and the reviewed power comparisons give W bounds for both
sets of exponents simultaneously. All constants are explicit functions
of A and the cosmological magnitude; the ratio retains its original
background exponents. This numerical implication does not stand in for
the full RR-64-B1 predecessor. -/
theorem rr64bW_bothWeightBounds {A X Xp Y Xe Xpe Ye s p pp gamma r lambda : ℝ}
    (hA : 0 < A) (hX : 0 < X) (hXp : 0 < Xp) (hY : 0 < Y) (hs : 0 < s)
    (hlambda : 0 ≤ lambda)
    (hXe : X ≤ Xe) (hXe1 : Xe ≤ 4*X)
    (hXpe : Xp ≤ Xpe) (hXpe1 : Xpe ≤ 4*Xp)
    (hYe : Y ≤ Ye) (hYe1 : Ye ≤ 256*Y)
    (hp0 : (Xe+Ye)/(A*Ye) ≤ p) (hp1 : p ≤ A*(Xe+Ye)/Ye)
    (hpp0 : (Xpe+Ye)/(A*Ye) ≤ pp) (hpp1 : pp ≤ A*(Xpe+Ye)/Ye)
    (hg0 : Xpe/(A*(Xpe+Ye)*s^2) ≤ gamma)
    (hg1 : gamma ≤ A*Xpe/((Xpe+Ye)*s^2))
    (hr0 : s/A ≤ r) (hr1 : r ≤ A*s) :
    (Xp+Y)/(256*A^2*(X+Y)) ≤ pp/p ∧
    lambda/(65536*A^6)*((Xp+Y)*Xp/((X+Y)^2*s)) ≤ (pp/p)^2*lambda*gamma*r ∧
    (pp/p)^2*lambda*gamma*r ≤ (65536*lambda*A^6)*((Xp+Y)*Xp/((X+Y)^2*s)) ∧
    lambda/(65536*A^6)*((Xpe+Ye)*Xpe/((Xe+Ye)^2*s)) ≤ (pp/p)^2*lambda*gamma*r ∧
    (pp/p)^2*lambda*gamma*r ≤ (65536*lambda*A^6)*((Xpe+Ye)*Xpe/((Xe+Ye)^2*s)) := by
  have hXe0 := hX.trans_le hXe
  have hXpe0 := hXp.trans_le hXpe
  have hYe0 := hY.trans_le hYe
  obtain ⟨ratio0,_,w0,w1⟩ := rr64bW_twoSidedWeight hA hXe0 hXpe0 hYe0 hs hlambda
    hp0 hp1 hpp0 hpp1 hg0 hg1 hr0 hr1
  have heX : Xe ≤ 256*X := hXe1.trans (by nlinarith only [hX])
  have heXp : Xpe ≤ 256*Xp := hXpe1.trans (by nlinarith only [hXp])
  obtain ⟨r0,_,b0,b1⟩ := rr64bW_weightConversion (by norm_num : (1 : ℝ) ≤ 256)
    hX hXp hY hs hXe heX hXpe heXp hYe hYe1
  have hA2 : 0 < A^2 := by positivity
  have hA6 : 0 < A^6 := by positivity
  refine ⟨?_,?_,?_,?_,?_⟩
  · calc
      _ = ((Xp+Y)/(256*(X+Y)))/A^2 := by field_simp
      _ ≤ ((Xpe+Ye)/(Xe+Ye))/A^2 := div_le_div_of_nonneg_right r0 hA2.le
      _ = (Xpe+Ye)/(A^2*(Xe+Ye)) := by field_simp
      _ ≤ _ := ratio0
  · calc
      _ = (lambda/A^6)*(((Xp+Y)*Xp/((X+Y)^2*s))/(256 : ℝ)^2) := by ring
      _ ≤ (lambda/A^6)*((Xpe+Ye)*Xpe/((Xe+Ye)^2*s)) :=
        mul_le_mul_of_nonneg_left b0 (div_nonneg hlambda hA6.le)
      _ ≤ _ := w0
  · calc
      _ ≤ (lambda*A^6)*((Xpe+Ye)*Xpe/((Xe+Ye)^2*s)) := w1
      _ ≤ (lambda*A^6)*((256 : ℝ)^2*((Xp+Y)*Xp/((X+Y)^2*s))) :=
        mul_le_mul_of_nonneg_left b1 (mul_nonneg hlambda hA6.le)
      _ = _ := by ring
  · apply le_trans _ w0
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply div_le_div_of_nonneg_left hlambda hA6
    nlinarith only [hA6]
  · apply w1.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith only [mul_nonneg hlambda hA6.le]

end CriticalCollapse.RrChainC
