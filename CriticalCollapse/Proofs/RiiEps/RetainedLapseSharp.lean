module

public import CriticalCollapse.Proofs.RiiEps.RetainedLapseMoments
public import CriticalCollapse.Proofs.RiiEps.RetainedWidthLoss
public import CriticalCollapse.Proofs.RiiEps.RetainedLapseRegionII

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set

/-- Graph node RIIE1-D2SHARP (BTHETA-RERUN §§2–3 and review C-AQ):
the capped middle lapse contribution obeys the sharp outgoing
remainder on the whole segment. Both curve comparisons retain their
coefficients. The cap gives a common majorant across saturation. -/
theorem retained_lapse_middle_sharp {n u b W Ccurve Cwidth loss : ℝ}
    (hn : 4 ≤ n) (hu : u ≤ b) (hb : b < 0) (hU1 : -u ≤ 1)
    (hW : 0 < W) (hc : 0 < Ccurve) (hw : 0 < Cwidth)
    (hloss : 0 < loss) (hloss1 : loss ≤ 23/64) :
    let U := -u
    let a := 1-1/(2*n)
    let h := a+2
    let beta := h/(2*n)
    let Y := W^(2*n-1)
    W ≤ Ccurve*(-b)^beta →
    W ≤ Cwidth*U^beta →
    loss/beta ≤ n-3 →
    W^(-3*n)*(∫ t in u..b, U^(-(1/2 : ℝ))/(U^h+Y)^2 *
      (((-t)^h+Y)*(-t)^h*(min 1 (Y/(-t)^h))^2)*(-t)^(-1-loss)) ≤
    (2*Ccurve^(loss/beta)*Cwidth^(n-3-loss/beta)/loss)*W*U^(-(25/4 : ℝ)) := by
  intro U a h beta Y hcurve hwidth hsmall
  have hn0 : 0 < n := by linarith
  have ha : 7/8 ≤ a := by
    have hdiv : 1/(2*n) ≤ (1/8 : ℝ) :=
      (div_le_iff₀ (by positivity : 0 < 2*n)).mpr (by linarith)
    dsimp [a]
    linarith
  have hbeta : 0 < beta := div_pos (by dsimp [h]; linarith) (by positivity)
  have hU : 0 < U := neg_pos.mpr (hu.trans_lt hb)
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  have hX : 0 < U^h := Real.rpow_pos_of_pos hU _
  have hdc : 0 < -b := neg_pos.mpr hb
  have hm := (retained_lapse_middle_moment hu hb ha hY hloss (by linarith)).1
  have hd := retained_curve_endpoint_loss hdc hW hbeta hc hloss.le hcurve
  have hcost : (0 : ℝ)+beta*(loss/beta) ≤ 23/64 := by
    rw [zero_add, mul_comm beta, div_mul_cancel₀ _ hbeta.ne']
    exact hloss1
  have hf := retained_width_with_loss hn hU hU1 hW hw hsmall hwidth hcost
  rw [sub_zero] at hf
  calc
    _ ≤ W^(-3*n)*((2*U^(-(1/2 : ℝ))/(U^h+Y)^2)*Y^2*((-b)^(-loss)/loss)) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ ≤ W^(-3*n)*((2*U^(-(1/2 : ℝ))/(U^h)^2)*Y^2*
        ((Ccurve^(loss/beta)*W^(-loss/beta))/loss)) := by
      have hden := le_add_of_nonneg_right (a := U^h) hY
      gcongr
    _ = (2*Ccurve^(loss/beta)/loss)*(W^(n-2-loss/beta)*U^(-2*a-9/2)) := by
      dsimp only [Y]
      rw [← Real.rpow_mul_natCast hW.le, ← Real.rpow_mul_natCast hU.le]
      simp only [Nat.cast_ofNat]
      rw [div_eq_mul_inv (2*U^(-(1/2 : ℝ))), ← Real.rpow_neg hU.le]
      have hwpow : W^(n-2-loss/beta) = W^(-3*n)*W^((2*n-1)*2)*W^(-loss/beta) := by
        rw [← Real.rpow_add hW, ← Real.rpow_add hW]
        congr 1
        ring
      have hupow : U^(-2*a-9/2) = U^(-(1/2 : ℝ))*U^(-(h*2)) := by
        rw [← Real.rpow_add hU]
        congr 1
        dsimp [h]
        ring
      rw [hwpow,hupow]
      ring
    _ ≤ (2*Ccurve^(loss/beta)/loss)*(Cwidth^(n-3-loss/beta)*W*U^(-(25/4 : ℝ))) :=
      mul_le_mul_of_nonneg_left hf (by positivity)
    _ = _ := by ring

/-- Graph node RIIE1-D2SHARP (BTHETA-RERUN §4 and review C-AQ):
the two saturated Region II lapse moments satisfy the sharp outgoing
bound after applying the actual matching-curve and strip-width powers. -/
theorem retained_lapse_regionII_sharp {n u c b bCurve W Ccurve Cwidth loss : ℝ}
    (hn : 4 ≤ n) (huc : u ≤ c) (hcb : c ≤ b) (hbc : b ≤ bCurve) (hb : bCurve < 0)
    (hU1 : -u ≤ 1) (hW : 0 < W) (hW1 : W ≤ 1) (hc : 0 < Ccurve) (hw : 0 < Cwidth)
    (hloss : 0 < loss) (hloss1 : loss ≤ 23/64) :
    let U := -u
    let a := 1-1/(2*n)
    let h := a+2
    let beta := h/(2*n)
    let Y := W^(2*n-1)
    (∀ t ∈ Icc c b, Y ≤ (-t)^h) →
    W ≤ Ccurve*(-bCurve)^beta →
    W ≤ Cwidth*U^beta →
    loss/beta ≤ n-3 →
    let f := fun (q t : ℝ) => U^(-(1/2 : ℝ)) *
      (((-t)^h+Y)/(-t)^h) * (-t)^q/(U^h+Y)^2
    (-bCurve)^(-(1/2 : ℝ))*(W^(n-1)*(∫ t in c..b, f (a+1/2-loss) t) +
      W^(2*n-2)*(∫ t in c..b, f (-1-loss) t)) ≤
      (2*Ccurve^(n/h)+2*Ccurve^(n/h+loss/beta)*Cwidth^(n-3-loss/beta)/loss) *
        W*U^(-(25/4 : ℝ)) := by
  intro U a h beta Y hSat hcurve hwidth hsmall f
  have hn0 : 0 < n := by linarith
  have ha : 7/8 ≤ a := by
    have hdiv : 1/(2*n) ≤ (1/8 : ℝ) :=
      (div_le_iff₀ (by positivity : 0 < 2*n)).mpr (by linarith)
    dsimp [a]
    linarith
  have ha1 : a ≤ 1 := sub_le_self _ (by positivity)
  have hh : 0 < h := by dsimp [h]; linarith
  have hbeta : 0 < beta := div_pos hh (by positivity)
  have hU : 0 < U := neg_pos.mpr ((huc.trans hcb).trans_lt (hbc.trans_lt hb))
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  have hb0 : 0 < -bCurve := neg_pos.mpr hb
  have hhalf : (1/2 : ℝ)/beta = n/h := by dsimp [beta]; field_simp
  have hq : n/h ≤ n-2 := by
    apply (div_le_iff₀ hh).mpr
    have ha' : 23/8 ≤ h := by dsimp [h]; linarith
    nlinarith [mul_nonneg (show 0 ≤ n-4 by linarith) (show 0 ≤ h-23/8 by linarith)]
  obtain ⟨hm1,hm2⟩ := retained_lapse_regionII_moments huc hcb (hbc.trans_lt hb)
    ha hY hloss (by linarith) hSat
  have hc1 := retained_curve_endpoint_loss hb0 hW hbeta hc (by norm_num : 0 ≤ (1/2 : ℝ)) hcurve
  rw [hhalf, show -(1/2 : ℝ)/beta = -(1/2/beta) by ring, hhalf] at hc1
  have hc2 : (-b)^(-loss) ≤ Ccurve^(loss/beta)*W^(-loss/beta) :=
    (Real.rpow_le_rpow_of_nonpos hb0 (neg_le_neg hbc) (neg_nonpos.mpr hloss.le)).trans
      (retained_curve_endpoint_loss hb0 hW hbeta hc hloss.le hcurve)
  have hcW : W^(n-1-n/h) ≤ W := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hW hW1
      (show 1 ≤ n-1-n/h by linarith)
  have hcU : U^(-a-3-loss) ≤ U^(-(25/4 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge hU hU1 (by linarith)
  have hf1 : (-bCurve)^(-(1/2 : ℝ))*(W^(n-1)*(∫ t in c..b, f (a+1/2-loss) t)) ≤
      (2*Ccurve^(n/h))*W*U^(-(25/4 : ℝ)) := by
    calc
      _ ≤ (-bCurve)^(-(1/2 : ℝ))*(W^(n-1)*(2*U^(-a-3-loss))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm1 (by positivity)) (by positivity)
      _ ≤ (Ccurve^(n/h)*W^(-(n/h)))*(W^(n-1)*(2*U^(-a-3-loss))) :=
        mul_le_mul_of_nonneg_right hc1 (by positivity)
      _ = (2*Ccurve^(n/h))*W^(n-1-n/h)*U^(-a-3-loss) := by
        rw [sub_eq_add_neg (n-1), Real.rpow_add hW]
        ring
      _ ≤ _ := by gcongr
  have hcost : (0 : ℝ)+beta*(loss/beta) ≤ 23/64 := by
    rw [zero_add, mul_comm beta, div_mul_cancel₀ _ hbeta.ne']
    exact hloss1
  have hwidth' := retained_width_with_loss hn hU hU1 hW hw hsmall hwidth hcost
  rw [sub_zero] at hwidth'
  have hWp : W^(2*n-2-n/h-loss/beta) ≤ W^(n-2-loss/beta) :=
    Real.rpow_le_rpow_of_exponent_ge hW hW1 (by linarith)
  have hf2 : (-bCurve)^(-(1/2 : ℝ))*(W^(2*n-2)*(∫ t in c..b, f (-1-loss) t)) ≤
      (2*Ccurve^(n/h+loss/beta)*Cwidth^(n-3-loss/beta)/loss)*W*U^(-(25/4 : ℝ)) := by
    calc
      _ ≤ (-bCurve)^(-(1/2 : ℝ))*(W^(2*n-2)*
          (2*U^(-2*a-9/2)*((Ccurve^(loss/beta)*W^(-loss/beta))/loss))) := by
        refine mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hm2.trans ?_) (by positivity)) (by positivity)
        gcongr
      _ ≤ (Ccurve^(n/h)*W^(-(n/h)))*(W^(2*n-2)*
          (2*U^(-2*a-9/2)*((Ccurve^(loss/beta)*W^(-loss/beta))/loss))) :=
        mul_le_mul_of_nonneg_right hc1 (by positivity)
      _ = (2*Ccurve^(n/h+loss/beta)/loss)*
          (W^(2*n-2-n/h-loss/beta)*U^(-2*a-9/2)) := by
        rw [Real.rpow_add hc, sub_eq_add_neg (2*n-2-n/h), sub_eq_add_neg (2*n-2),
          Real.rpow_add hW, Real.rpow_add hW]
        ring
      _ ≤ (2*Ccurve^(n/h+loss/beta)/loss)*(W^(n-2-loss/beta)*U^(-2*a-9/2)) := by gcongr
      _ ≤ (2*Ccurve^(n/h+loss/beta)/loss)*
          (Cwidth^(n-3-loss/beta)*W*U^(-(25/4 : ℝ))) :=
        mul_le_mul_of_nonneg_left hwidth' (by positivity)
      _ = _ := by ring
  rw [mul_add]
  exact (add_le_add hf1 hf2).trans_eq (by ring)

end CriticalCollapse.RiiEps
