module

public import CriticalCollapse.Proofs.RiiEps.RealBulkIntegrals
public import CriticalCollapse.Proofs.RiiEps.RetainedWidthLoss

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set MeasureTheory

/-- Graph node RIIE1-D2SHARP (BTHETA-RERUN §4): the continuous cap
for the saturated Region II lapse contributions gives the same two
sharp moment bounds on the full characteristic. -/
theorem retained_lapse_regionII_capped_moments {u b a Y loss : ℝ}
    (hub : u ≤ b) (hb : b < 0) (ha : 7/8 ≤ a)
    (hY : 0 ≤ Y) (hloss : 0 < loss) (hloss1 : loss ≤ 1) :
    let U := -u
    let h := a+2
    let f := fun (q t : ℝ) => U^(-(1/2 : ℝ)) *
      (min 2 (((-t)^h+Y)/(-t)^h)) * (-t)^q/(U^h+Y)^2
    (∫ t in u..b, f (a+1/2-loss) t) ≤ 2*U^(-a-3-loss) ∧
    (∫ t in u..b, f (-1-loss) t) ≤ 2*U^(-2*a-9/2)*((-b)^(-loss)/loss) := by
  intro U h f
  have hU : 0 < U := neg_pos.mpr (hub.trans_lt hb)
  have hX : 0 < U^h := Real.rpow_pos_of_pos hU _
  have hd : 0 < U^h+Y := by positivity
  have hs (t : ℝ) (ht : t ∈ Icc u b) : 0 < -t := neg_pos.mpr (ht.2.trans_lt hb)
  have hp (q : ℝ) : ContinuousOn (fun t : ℝ => (-t)^q) (Icc u b) :=
    continuousOn_id.neg.rpow_const fun t ht => Or.inl (hs t ht).ne'
  have hf (q : ℝ) : ContinuousOn (f q) (Icc u b) :=
    (((continuousOn_const.mul (continuousOn_const.inf (((hp h).add continuousOn_const).div (hp h)
      (fun t ht => (Real.rpow_pos_of_pos (hs t ht) h).ne')))).mul (hp q)).div_const _)
  let C := 2*U^(-2*a-9/2)
  have hC : 0 ≤ C := by positivity
  have hcoeff : U^(-(1/2 : ℝ))*2/(U^h)^2 = C := by
    dsimp only [C, h]
    rw [← Real.rpow_mul_natCast hU.le, Nat.cast_ofNat, div_eq_mul_inv,
      ← Real.rpow_neg hU.le, mul_comm (U ^ (-(1/2 : ℝ))) 2, mul_assoc,
      ← Real.rpow_add hU]
    congr 2
    ring
  have hbound (q : ℝ) : (∫ t in u..b, f q t) ≤ C*(∫ t in u..b, (-t)^q) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hub ((hf q).intervalIntegrable_of_Icc hub)
      ((continuousOn_const.mul (hp q)).intervalIntegrable_of_Icc hub) ?_
    intro t ht
    have ht0 := hs t ht
    have hrat := min_le_left (2 : ℝ) (((-t)^h+Y)/(-t)^h)
    have hnonneg : 0 ≤ (-t)^q := Real.rpow_nonneg ht0.le _
    have hden := le_add_of_nonneg_right (a := U^h) hY
    calc
      _ ≤ U^(-(1/2 : ℝ))*2*(-t)^q/(U^h+Y)^2 := by dsimp only [f]; gcongr
      _ ≤ U^(-(1/2 : ℝ))*2*(-t)^q/(U^h)^2 := by gcongr
      _ = _ := by rw [← hcoeff]; ring
  constructor
  · let q := a+1/2-loss
    have hq : 1 ≤ q+1 := by dsimp [q]; linarith
    calc
      _ ≤ C*(∫ t in u..b, (-t)^q) := hbound q
      _ ≤ C*(U^(q+1)/(q+1)) :=
        mul_le_mul_of_nonneg_left (negative_power_integral_upper (by linarith) hb.le) hC
      _ ≤ C*(U^(q+1)) :=
        mul_le_mul_of_nonneg_left (div_le_self (Real.rpow_nonneg hU.le _) hq) hC
      _ = _ := by
        dsimp only [C]
        rw [mul_assoc, ← Real.rpow_add hU]
        congr 2
        dsimp [q]
        ring
  · exact (hbound (-1-loss)).trans (mul_le_mul_of_nonneg_left
      (by simpa only [show -1-loss+1 = -loss by ring, show -(-1-loss)-1 = loss by ring]
        using negative_power_integral_lower_endpoint hub hb (show -1-loss < -1 by linarith)) hC)

/-- Graph node RIIE1-D2SHARP (BTHETA-RERUN §4 and review C-AQ):
the continuous Region II majorant gives the sharp outgoing bound on
the full segment after applying the two source width comparisons. -/
theorem retained_lapse_regionII_capped_sharp {n u b W Ccurve Cwidth loss : ℝ}
    (hn : 4 ≤ n) (hub : u ≤ b) (hb : b < 0)
    (hU1 : -u ≤ 1) (hW : 0 < W) (hW1 : W ≤ 1) (hc : 0 < Ccurve) (hw : 0 < Cwidth)
    (hloss : 0 < loss) (hloss1 : loss ≤ 23/64) :
    let U := -u
    let a := 1-1/(2*n)
    let h := a+2
    let beta := h/(2*n)
    let Y := W^(2*n-1)
    W ≤ Ccurve*(-b)^beta →
    W ≤ Cwidth*U^beta →
    loss/beta ≤ n-3 →
    let f := fun (q t : ℝ) => U^(-(1/2 : ℝ)) *
      (min 2 (((-t)^h+Y)/(-t)^h)) * (-t)^q/(U^h+Y)^2
    W^(-(n/h))*(W^(n-1)*(∫ t in u..b, f (a+1/2-loss) t) +
      W^(2*n-2)*(∫ t in u..b, f (-1-loss) t)) ≤
      (2+2*Ccurve^(loss/beta)*Cwidth^(n-3-loss/beta)/loss) *
        W*U^(-(25/4 : ℝ)) := by
  intro U a h beta Y hcurve hwidth hsmall f
  have hn0 : 0 < n := by linarith
  have ha : 7/8 ≤ a := by
    have hdiv : 1/(2*n) ≤ (1/8 : ℝ) :=
      (div_le_iff₀ (by positivity : 0 < 2*n)).mpr (by linarith)
    dsimp [a]
    linarith
  have ha1 : a ≤ 1 := sub_le_self _ (by positivity)
  have hh : 0 < h := by dsimp [h]; linarith
  have hbeta : 0 < beta := div_pos hh (by positivity)
  have hU : 0 < U := neg_pos.mpr (hub.trans_lt hb)
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  have hb0 : 0 < -b := neg_pos.mpr hb
  have hq : n/h ≤ n-2 := by
    apply (div_le_iff₀ hh).mpr
    have ha' : 23/8 ≤ h := by dsimp [h]; linarith
    nlinarith [mul_nonneg (show 0 ≤ n-4 by linarith) (show 0 ≤ h-23/8 by linarith)]
  obtain ⟨hm1,hm2⟩ := retained_lapse_regionII_capped_moments hub hb ha hY hloss (by linarith)
  have hc2 : (-b)^(-loss) ≤ Ccurve^(loss/beta)*W^(-loss/beta) :=
    retained_curve_endpoint_loss hb0 hW hbeta hc hloss.le hcurve
  have hcW : W^(n-1-n/h) ≤ W := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hW hW1
      (show 1 ≤ n-1-n/h by linarith)
  have hcU : U^(-a-3-loss) ≤ U^(-(25/4 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge hU hU1 (by linarith)
  have hf1 : W^(-(n/h))*(W^(n-1)*(∫ t in u..b, f (a+1/2-loss) t)) ≤
      2*W*U^(-(25/4 : ℝ)) := by
    calc
      _ ≤ W^(-(n/h))*(W^(n-1)*(2*U^(-a-3-loss))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm1 (by positivity)) (by positivity)
      _ = 2*W^(n-1-n/h)*U^(-a-3-loss) := by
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
  have hf2 : W^(-(n/h))*(W^(2*n-2)*(∫ t in u..b, f (-1-loss) t)) ≤
      (2*Ccurve^(loss/beta)*Cwidth^(n-3-loss/beta)/loss)*W*U^(-(25/4 : ℝ)) := by
    calc
      _ ≤ W^(-(n/h))*(W^(2*n-2)*
          (2*U^(-2*a-9/2)*((Ccurve^(loss/beta)*W^(-loss/beta))/loss))) := by
        refine mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hm2.trans ?_) (by positivity)) (by positivity)
        gcongr
      _ = (2*Ccurve^(loss/beta)/loss)*
          (W^(2*n-2-n/h-loss/beta)*U^(-2*a-9/2)) := by
        rw [sub_eq_add_neg (2*n-2-n/h), sub_eq_add_neg (2*n-2),
          Real.rpow_add hW, Real.rpow_add hW]
        ring
      _ ≤ (2*Ccurve^(loss/beta)/loss)*(W^(n-2-loss/beta)*U^(-2*a-9/2)) := by gcongr
      _ ≤ (2*Ccurve^(loss/beta)/loss)*
          (Cwidth^(n-3-loss/beta)*W*U^(-(25/4 : ℝ))) :=
        mul_le_mul_of_nonneg_left hwidth' (by positivity)
      _ = _ := by ring
  rw [mul_add]
  exact (add_le_add hf1 hf2).trans_eq (by ring)

end CriticalCollapse.RiiEps
