module

public import CriticalCollapse.Proofs.RiiEps.RealBulkIntegrals
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.SecondRadialMoments

@[expose] public section

/- Adapted from CriticalCollapse.Proofs.RiiEps.RetainedLapseMoments. -/
namespace CriticalCollapse.RiiEps.FirstStripD2
open Set MeasureTheory

private theorem lapse_capped_product {x Y : ℝ} (hx : 0 < x) (hY : 0 ≤ Y) :
    (x+Y)*x*(min 1 (Y/x))^2 ≤ 2*Y^2 ∧
    (x+Y)*x*(min 1 (Y/x))^2 ≤ 2*Y*x := by
  rcases le_total x Y with h | h
  · rw [min_eq_left ((one_le_div hx).mpr h), one_pow, mul_one]
    have hh : x+Y ≤ 2*Y := by linarith
    have bound := mul_le_mul_of_nonneg_right hh hx.le
    exact ⟨bound.trans (by rw [pow_two, ← mul_assoc]; exact
      mul_le_mul_of_nonneg_left h (by positivity)),bound⟩
  · rw [min_eq_right ((div_le_one hx).mpr h)]
    have heq : (x+Y)*x*(Y/x)^2 = (x+Y)*Y^2/x := by field_simp
    rw [heq]
    have hh : x+Y ≤ 2*x := by linarith
    have hh' := mul_le_mul_of_nonneg_right hh (sq_nonneg Y)
    have bound : (x+Y)*Y^2/x ≤ 2*Y^2 := (div_le_iff₀ hx).mpr (by linarith)
    constructor
    · exact bound
    · exact bound.trans (by nlinarith [mul_nonneg hY (sub_nonneg.mpr h)])

private theorem lapse_moment_upper {u b q C : ℝ} {f : ℝ → ℝ}
    (hu : u ≤ b) (hb : b < 0) (hC : 0 ≤ C) (hq : 1 ≤ q+1)
    (hf : ContinuousOn f (Icc u b))
    (hpoint : ∀ t ∈ Icc u b, f t ≤ C*(-t)^q) :
    (∫ t in u..b, f t) ≤ C*(-u)^(q+1) := by
  have cp : ContinuousOn (fun t : ℝ => (-t)^q) (Icc u b) :=
    continuousOn_id.neg.rpow_const fun t ht => Or.inl (neg_pos.mpr (ht.2.trans_lt hb)).ne'
  calc
    _ ≤ ∫ t in u..b, C*(-t)^q :=
      intervalIntegral.integral_mono_on hu (hf.intervalIntegrable_of_Icc hu)
        ((continuousOn_const.mul cp).intervalIntegrable_of_Icc hu) hpoint
    _ = C*(∫ t in u..b, (-t)^q) := by rw [intervalIntegral.integral_const_mul]
    _ ≤ C*((-u)^(q+1)/(q+1)) :=
      mul_le_mul_of_nonneg_left (negative_power_integral_upper (by linarith) hb.le) hC
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_self (Real.rpow_nonneg (neg_pos.mpr (hu.trans_lt hb)).le _) hq) hC

/-- Graph node RIIE1-D2SHARP (BTHETA-RERUN §1): the relative lapse
coefficient applied to the pure incoming background jet costs only the
incoming loss. -/
theorem retained_lapse_pure_moment {u b a Y loss : ℝ}
    (hu : u ≤ b) (hb : b < 0) (ha : 7/8 ≤ a) (hY : 0 ≤ Y)
    (hloss : loss ≤ 3/8) :
    let U := -u
    let h := a+2
    (∫ t in u..b, U^(-(1/2 : ℝ))*((-t)^h+Y)*
        (-t)^(a-1/2-loss)/(U^h+Y)^2) ≤ U^(-2-loss) := by
  intro U h
  have hU : 0 < U := neg_pos.mpr (hu.trans_lt hb)
  have hX : 0 < U^h := Real.rpow_pos_of_pos hU _
  have hd : 0 < U^h+Y := by positivity
  have ht (t : ℝ) (hm : t ∈ Icc u b) : 0 < -t := neg_pos.mpr (hm.2.trans_lt hb)
  have hp (q : ℝ) : ContinuousOn (fun t : ℝ => (-t)^q) (Icc u b) :=
    continuousOn_id.neg.rpow_const fun t hm => Or.inl (ht t hm).ne'
  have hc : ContinuousOn (fun t : ℝ => U^(-(1/2 : ℝ))*((-t)^h+Y)*
      (-t)^(a-1/2-loss)/(U^h+Y)^2) (Icc u b) :=
    (((continuousOn_const.mul ((hp h).add continuousOn_const)).mul
    (hp (a-1/2-loss))).div_const ((U^h+Y)^2))
  have hm := lapse_moment_upper (q := a-1/2-loss) (C := U^(-a-5/2))
    hu hb (by positivity) (by linarith) hc
  calc
    _ ≤ U^(-a-5/2)*U^(a-1/2-loss+1) := by
      apply hm
      intro t hm'
      have hnonneg := (ht t hm').le
      have hden := le_add_of_nonneg_right (a := U^h) hY
      have hx : (-t)^h ≤ U^h := Real.rpow_le_rpow (ht t hm').le
        (neg_le_neg hm'.1) (by dsimp [h]; linarith)
      calc
        _ ≤ U^(-(1/2 : ℝ))*(U^h+Y)*(-t)^(a-1/2-loss)/(U^h+Y)^2 := by gcongr
        _ = U^(-(1/2 : ℝ))/(U^h+Y)*(-t)^(a-1/2-loss) := by field_simp
        _ ≤ U^(-(1/2 : ℝ))/U^h*(-t)^(a-1/2-loss) := by gcongr
        _ = _ := by
          rw [div_eq_mul_inv, ← Real.rpow_neg hU.le, ← Real.rpow_add hU]
          congr 2
          dsimp [h]
          ring
    _ = _ := by rw [← Real.rpow_add hU]; congr 1; ring

/-- Graph node RIIE1-D2SHARP (BTHETA-RERUN §§2–3): a single capped
middle lapse moment gives the small-outgoing bound with the curve
endpoint loss, and the large-outgoing bound with the observation loss. -/
theorem retained_lapse_middle_moment {u b a Y loss : ℝ}
    (hu : u ≤ b) (hb : b < 0) (ha : 7/8 ≤ a) (hY : 0 ≤ Y)
    (hloss : 0 < loss) (hloss1 : loss ≤ 1) :
    let U := -u
    let h := a+2
    let f := fun t : ℝ => U^(-(1/2 : ℝ))/(U^h+Y)^2 *
      (((-t)^h+Y)*(-t)^h*(min 1 (Y/(-t)^h))^2)*(-t)^(-1-loss)
    (∫ t in u..b, f t) ≤
      (2*U^(-(1/2 : ℝ))/(U^h+Y)^2)*Y^2*((-b)^(-loss)/loss) ∧
    (∫ t in u..b, f t) ≤
      (2*U^(-(1/2 : ℝ))/(U^h+Y)^2)*Y*U^(h-loss) := by
  intro U h f
  have hU : 0 < U := neg_pos.mpr (hu.trans_lt hb)
  have ht (t : ℝ) (hm : t ∈ Icc u b) : 0 < -t := neg_pos.mpr (hm.2.trans_lt hb)
  have hp (q : ℝ) : ContinuousOn (fun t : ℝ => (-t)^q) (Icc u b) :=
    continuousOn_id.neg.rpow_const fun t hm => Or.inl (ht t hm).ne'
  let C := U^(-(1/2 : ℝ))/(U^h+Y)^2
  have hC : 0 ≤ C := by positivity
  have hratio : ContinuousOn (fun t : ℝ => Y/(-t)^h) (Icc u b) :=
    continuousOn_const.div (hp h) fun t hm => (Real.rpow_pos_of_pos (ht t hm) _).ne'
  have hf : ContinuousOn f (Icc u b) :=
    ((continuousOn_const.mul ((((hp h).add continuousOn_const).mul (hp h)).mul
      ((ContinuousOn.inf continuousOn_const hratio).pow 2))).mul (hp _))
  have hpnt t (hm : t ∈ Icc u b) :=
    lapse_capped_product (Real.rpow_pos_of_pos (ht t hm) h) hY
  constructor
  · calc
      _ ≤ ∫ t in u..b, (2*C*Y^2)*(-t)^(-1-loss) := by
        refine intervalIntegral.integral_mono_on hu (hf.intervalIntegrable_of_Icc hu)
          ((continuousOn_const.mul (hp _)).intervalIntegrable_of_Icc hu) ?_
        intro t hm
        calc
          f t ≤ C*(2*Y^2)*(-t)^(-1-loss) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpnt t hm).1 hC)
              (Real.rpow_nonneg (ht t hm).le _)
          _ = _ := by ring
      _ = (2*C*Y^2)*(∫ t in u..b, (-t)^(-1-loss)) := by rw [intervalIntegral.integral_const_mul]
      _ ≤ _ := by
        dsimp only [C]
        rw [show 2 * U ^ (-(1/2 : ℝ)) / (U^h+Y)^2 =
          2*(U ^ (-(1/2 : ℝ)) / (U^h+Y)^2) by ring]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa only [show -1-loss+1 = -loss by ring, show -(-1-loss)-1 = loss by ring]
          using negative_power_integral_lower_endpoint hu hb (show -1-loss < -1 by linarith)
  · have hc' : 0 ≤ 2*C*Y := by positivity
    have hm := lapse_moment_upper (q := h-1-loss) (C := 2*C*Y)
      hu hb hc' (by dsimp [h]; linarith) hf
    calc
      _ ≤ 2*C*Y*U^(h-1-loss+1) := by
        apply hm
        intro t hmem
        calc
          f t ≤ C*(2*Y*(-t)^h)*(-t)^(-1-loss) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpnt t hmem).2 hC)
              (Real.rpow_nonneg (ht t hmem).le _)
          _ = (2*C*Y)*((-t)^h*(-t)^(-1-loss)) := by ring
          _ = _ := by
            rw [← Real.rpow_add (ht t hmem), show h+(-1-loss) = h-1-loss by ring]
      _ = _ := by
        rw [show h-1-loss+1 = h-loss by ring]
        dsimp [C]
        ring

end CriticalCollapse.RiiEps.FirstStripD2

/- Adapted from CriticalCollapse.Proofs.RiiEps.RetainedLapseRegionII. -/
namespace CriticalCollapse.RiiEps.FirstStripD2
open Set MeasureTheory

/-- Graph node RIIE1-D2SHARP (BTHETA-RERUN §4): on the saturated part
of the characteristic, the two differentiated Region II lapse terms
retain their respective incoming and curve-endpoint losses. The
denominator is evaluated at the observation point even when the interval
is clipped. -/
theorem retained_lapse_regionII_moments {u c b a Y loss : ℝ}
    (huc : u ≤ c) (hcb : c ≤ b) (hb : b < 0) (ha : 7/8 ≤ a)
    (hY : 0 ≤ Y) (hloss : 0 < loss) (hloss1 : loss ≤ 1)
    (hSat : ∀ t ∈ Icc c b, Y ≤ (-t)^(a+2)) :
    let U := -u
    let h := a+2
    let f := fun (q t : ℝ) => U^(-(1/2 : ℝ)) *
      (((-t)^h+Y)/(-t)^h) * (-t)^q/(U^h+Y)^2
    (∫ t in c..b, f (a+1/2-loss) t) ≤ 2*U^(-a-3-loss) ∧
    (∫ t in c..b, f (-1-loss) t) ≤ 2*U^(-2*a-9/2)*((-b)^(-loss)/loss) := by
  intro U h f
  have hU : 0 < U := neg_pos.mpr ((huc.trans hcb).trans_lt hb)
  have hX : 0 < U^h := Real.rpow_pos_of_pos hU _
  have hd : 0 < U^h+Y := by positivity
  have hs (t : ℝ) (ht : t ∈ Icc c b) : 0 < -t := neg_pos.mpr (ht.2.trans_lt hb)
  have hp (q : ℝ) : ContinuousOn (fun t : ℝ => (-t)^q) (Icc c b) :=
    continuousOn_id.neg.rpow_const fun t ht => Or.inl (hs t ht).ne'
  have hf (q : ℝ) : ContinuousOn (f q) (Icc c b) :=
    (((continuousOn_const.mul (((hp h).add continuousOn_const).div (hp h)
      (fun t ht => (Real.rpow_pos_of_pos (hs t ht) h).ne'))).mul (hp q)).div_const _)
  let C := 2*U^(-2*a-9/2)
  have hC : 0 ≤ C := by positivity
  have hcoeff : U^(-(1/2 : ℝ))*2/(U^h)^2 = C := by
    dsimp only [C, h]
    rw [← Real.rpow_mul_natCast hU.le, Nat.cast_ofNat, div_eq_mul_inv,
      ← Real.rpow_neg hU.le, mul_comm (U ^ (-(1/2 : ℝ))) 2, mul_assoc,
      ← Real.rpow_add hU]
    congr 2
    ring
  have hbound (q : ℝ) : (∫ t in c..b, f q t) ≤ C*(∫ t in c..b, (-t)^q) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hcb ((hf q).intervalIntegrable_of_Icc hcb)
      ((continuousOn_const.mul (hp q)).intervalIntegrable_of_Icc hcb) ?_
    intro t ht
    have ht0 := hs t ht
    have hx : 0 < (-t)^h := Real.rpow_pos_of_pos ht0 _
    have hrat : ((-t)^h+Y)/(-t)^h ≤ 2 := (div_le_iff₀ hx).2 (by linarith [hSat t ht])
    have hnonneg : 0 ≤ (-t)^q := Real.rpow_nonneg ht0.le _
    have hden := le_add_of_nonneg_right (a := U^h) hY
    calc
      _ ≤ U^(-(1/2 : ℝ))*2*(-t)^q/(U^h+Y)^2 := by dsimp only [f]; gcongr
      _ ≤ U^(-(1/2 : ℝ))*2*(-t)^q/(U^h)^2 := by gcongr
      _ = _ := by rw [← hcoeff]; ring
  constructor
  · let q := a+1/2-loss
    have hq : 1 ≤ q+1 := by dsimp [q]; linarith
    have hc : 0 < -c := neg_pos.mpr (hcb.trans_lt hb)
    calc
      _ ≤ C*(∫ t in c..b, (-t)^q) := hbound q
      _ ≤ C*((-c)^(q+1)/(q+1)) :=
        mul_le_mul_of_nonneg_left (negative_power_integral_upper (by linarith) hb.le) hC
      _ ≤ C*((-c)^(q+1)) :=
        mul_le_mul_of_nonneg_left (div_le_self (Real.rpow_nonneg hc.le _) hq) hC
      _ ≤ C*U^(q+1) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hc.le (neg_le_neg huc) (by linarith)) hC
      _ = _ := by
        dsimp only [C]
        rw [mul_assoc, ← Real.rpow_add hU]
        congr 2
        dsimp [q]
        ring
  · exact (hbound (-1-loss)).trans (mul_le_mul_of_nonneg_left
      (by simpa only [show -1-loss+1 = -loss by ring, show -(-1-loss)-1 = loss by ring]
        using negative_power_integral_lower_endpoint hcb hb (show -1-loss < -1 by linarith)) hC)

end CriticalCollapse.RiiEps.FirstStripD2

/- Adapted from CriticalCollapse.Proofs.RiiEps.RetainedLapseSharp. -/
namespace CriticalCollapse.RiiEps.FirstStripD2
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

end CriticalCollapse.RiiEps.FirstStripD2

/- Adapted from CriticalCollapse.Proofs.RiiEps.RetainedLapseCappedRegionII. -/
namespace CriticalCollapse.RiiEps.FirstStripD2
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

end CriticalCollapse.RiiEps.FirstStripD2

/- Adapted from CriticalCollapse.Proofs.RiiEps.RetainedLapseEnvelopeIntegral. -/
namespace CriticalCollapse.RiiEps.FirstStripD2
open Set MeasureTheory

/-- Graph node RIIE1-D2SHARP (review C-AQ, lapse part of J₄):
the three background second-jet terms integrate against the damped
lapse weight with the pure incoming loss and the sharp outgoing
remainder. The saturated term is bounded by a continuous cap. -/
theorem retained_lapse_envelope_integral
    {n u b W Ccurve Cwidth B loss : ℝ}
    (hn : 4 ≤ n) (hub : u ≤ b) (hb : b < 0) (hU1 : -u ≤ 1)
    (hW : 0 < W) (hW1 : W ≤ 1) (hc : 0 < Ccurve) (hw : 0 < Cwidth) (hB : 0 < B)
    (hloss : 0 < loss) (hloss1 : loss ≤ 23/64) :
    let U := -u
    let a := 1-1/(2*n)
    let h := a+2
    let beta := h/(2*n)
    let Y := W^(2*n-1)
    W ≤ Ccurve*(-b)^beta →
    W ≤ Cwidth*U^beta →
    loss/beta ≤ n-3 →
    let damping := fun t : ℝ => U^(-(1/2 : ℝ))*((-t)^h+Y)*(-t)^(a+3/2-loss)/(U^h+Y)^2
    let theta := fun t : ℝ =>
      let s := -t
      let X := s^h
      s^(-(2 : ℝ)) + s^(-(1/2 : ℝ))*W^(-3*n)*min 1 ((Y/X)^2) +
        if Y < X then X⁻¹^2*(B*W^(2*n/h))^(-(1/2 : ℝ))*W^(n-1)*
          (s^(a+1)+s^(-(1/2 : ℝ))*W^(n-1)) else 0
    ∀ (f : ℝ → ℝ), ContinuousOn f (Icc u b) →
      (∀ t ∈ Icc u b, f t ≤ damping t*theta t) →
      let C := Ccurve^(loss/beta)*Cwidth^(n-3-loss/beta)/loss
      (∫ t in u..b, f t) ≤
        U^(-2-loss)+(2*C+B^(-(1/2 : ℝ))*(2+2*C))*W*U^(-(25/4 : ℝ)) := by
  intro U a h beta Y hCurve hWidth hSmall damping theta f cf hF C
  have hU : 0 < U := neg_pos.mpr (hub.trans_lt hb)
  have hY : 0 ≤ Y := by dsimp only [Y]; positivity
  have ha : 7/8 ≤ a := by
    have hd : 1/(2*n) ≤ (1/8 : ℝ) :=
      (div_le_iff₀ (by positivity : 0 < 2*n)).mpr (by linarith)
    dsimp only [a]
    linarith
  have hh : 0 < h := by dsimp only [h]; linarith
  let F0 := fun t : ℝ => U^(-(1/2 : ℝ))*((-t)^h+Y)*(-t)^(a-1/2-loss)/(U^h+Y)^2
  let F1 := fun t : ℝ => U^(-(1/2 : ℝ))/(U^h+Y)^2 *
      (((-t)^h+Y)*(-t)^h*(min 1 (Y/(-t)^h))^2)*(-t)^(-1-loss)
  let F2 := fun q t : ℝ => U^(-(1/2 : ℝ))*min 2 (((-t)^h+Y)/(-t)^h)*(-t)^q/(U^h+Y)^2
  let E := fun t : ℝ => W^(-(n/h))*(W^(n-1)*F2 (a+1/2-loss) t+W^(2*n-2)*F2 (-1-loss) t)
  have hs (t : ℝ) (ht : t ∈ Icc u b) : 0 < -t := neg_pos.mpr (ht.2.trans_lt hb)
  have cp (q : ℝ) : ContinuousOn (fun t : ℝ => (-t)^q) (Icc u b) :=
    continuousOn_id.neg.rpow_const (fun t ht => Or.inl (hs t ht).ne')
  have cF0 : ContinuousOn F0 (Icc u b) :=
    (((continuousOn_const.mul ((cp h).add continuousOn_const)).mul (cp _)).div_const _)
  have cF1 : ContinuousOn F1 (Icc u b) :=
    ((continuousOn_const.mul ((((cp h).add continuousOn_const).mul (cp h)).mul
      ((continuousOn_const.inf (continuousOn_const.div (cp h)
        (fun t ht => (Real.rpow_pos_of_pos (hs t ht) h).ne'))).pow 2))).mul (cp _))
  have cF2 (q : ℝ) : ContinuousOn (F2 q) (Icc u b) :=
    (((continuousOn_const.mul (continuousOn_const.inf (((cp h).add continuousOn_const).div
      (cp h) (fun t ht => (Real.rpow_pos_of_pos (hs t ht) h).ne')))).mul (cp q)).div_const _)
  have cE : ContinuousOn E (Icc u b) :=
    continuousOn_const.mul ((continuousOn_const.mul (cF2 _)).add (continuousOn_const.mul (cF2 _)))
  have hm0 : (∫ t in u..b, F0 t) ≤ U^(-2-loss) :=
    retained_lapse_pure_moment hub hb ha hY (by linarith)
  have hm1 : W^(-3*n)*(∫ t in u..b, F1 t) ≤ (2*C)*W*U^(-(25/4 : ℝ)) := by
    have hm := retained_lapse_middle_sharp hn hub hb hU1 hW hc hw hloss hloss1 hCurve hWidth hSmall
    refine hm.trans_eq ?_
    dsimp only [C]
    ring
  have hmE : (∫ t in u..b, E t) ≤ (2+2*C)*W*U^(-(25/4 : ℝ)) := by
    have int1 : IntervalIntegrable (fun t => W^(n-1)*F2 (a+1/2-loss) t) volume u b :=
      (continuousOn_const.mul (cF2 _)).intervalIntegrable_of_Icc hub
    have int2 : IntervalIntegrable (fun t => W^(2*n-2)*F2 (-1-loss) t) volume u b :=
      (continuousOn_const.mul (cF2 _)).intervalIntegrable_of_Icc hub
    dsimp only [E]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add int1 int2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hm := retained_lapse_regionII_capped_sharp hn hub hb hU1 hW hW1 hc hw hloss hloss1
      hCurve hWidth hSmall
    refine hm.trans_eq ?_
    dsimp only [C]
    ring
  have hpoint (t : ℝ) (ht : t ∈ Icc u b) :
      damping t*theta t ≤ F0 t+W^(-3*n)*F1 t+B^(-(1/2 : ℝ))*E t := by
    let s := -t
    let X := s^h
    have hs0 := hs t ht
    have hX : 0 < X := Real.rpow_pos_of_pos hs0 _
    have hD : 0 < U^h+Y := add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hU _) hY
    have h0 : damping t*s^(-(2 : ℝ)) = F0 t := by
      dsimp only [damping,F0,s]
      rw [div_mul_eq_mul_div,mul_assoc (U^_ * ((-t)^h+Y)),← Real.rpow_add hs0]
      congr 3
      ring
    have hpow : s^(a+3/2-loss)*s^(-(1/2 : ℝ)) = X*s^(-1-loss) := by
      dsimp only [X,h]
      rw [← Real.rpow_add hs0,← Real.rpow_add hs0]
      congr 1
      ring
    have hmin : min 1 ((Y/X)^2) = (min 1 (Y/X))^2 := by
      by_cases H : 1 ≤ Y/X
      · rw [min_eq_left H,min_eq_left (one_le_pow₀ H),one_pow]
      · have H' := le_of_not_ge H
        have hsq : (Y/X)^2 ≤ 1 := by
          simpa only [one_pow] using (pow_le_pow_left₀ (div_nonneg hY hX.le) H' 2)
        rw [min_eq_right H',min_eq_right hsq]
    have h1 : damping t*(s^(-(1/2 : ℝ))*W^(-3*n)*min 1 ((Y/X)^2)) = W^(-3*n)*F1 t := by
      rw [hmin]
      dsimp only [damping,F1]
      change (U^(-(1/2 : ℝ))*(X+Y)*s^(a+3/2-loss)/(U^h+Y)^2)*
          (s^(-(1/2 : ℝ))*W^(-3*n)*(min 1 (Y/X))^2) =
        W^(-3*n)*(U^(-(1/2 : ℝ))/(U^h+Y)^2*((X+Y)*X*(min 1 (Y/X))^2)*s^(-1-loss))
      calc
        _ = (W^(-3*n)*(U^(-(1/2 : ℝ))/(U^h+Y)^2)*((X+Y)*(min 1 (Y/X))^2))*
              (s^(a+3/2-loss)*s^(-(1/2 : ℝ))) := by ring
        _ = _ := by rw [hpow]; ring
    have h2 : damping t*(if Y < X then X⁻¹^2*(B*W^(2*n/h))^(-(1/2 : ℝ))*W^(n-1)*
        (s^(a+1)+s^(-(1/2 : ℝ))*W^(n-1)) else 0) ≤ B^(-(1/2 : ℝ))*E t := by
      by_cases sat : Y < X
      · have hcap : min 2 ((X+Y)/X) = (X+Y)/X :=
          min_eq_right ((div_le_iff₀ hX).2 (by linarith only [sat]))
        have hscale : (B*W^(2*n/h))^(-(1/2 : ℝ)) = B^(-(1/2 : ℝ))*W^(-(n/h)) := by
          rw [Real.mul_rpow hB.le (by positivity), ← Real.rpow_mul hW.le]
          congr 2
          ring
        have hEa : s^(a+3/2-loss)*s^(a+1) = X*s^(a+1/2-loss) := by
          dsimp only [X,h]
          rw [← Real.rpow_add hs0,← Real.rpow_add hs0]
          congr 1
          ring
        have hWpow : W^(n-1)*W^(n-1) = W^(2*n-2) := by
          rw [← Real.rpow_add hW]
          congr 1
          ring
        rw [ite_eq_left sat,hscale]
        apply le_of_eq
        dsimp only [damping,E,F2]
        change (U^(-(1/2 : ℝ))*(X+Y)*s^(a+3/2-loss)/(U^h+Y)^2)*
            (X⁻¹^2*(B^(-(1/2 : ℝ))*W^(-(n/h)))*W^(n-1)*(s^(a+1)+s^(-(1/2 : ℝ))*W^(n-1))) =
          B^(-(1/2 : ℝ))*(W^(-(n/h))*(W^(n-1)*(U^(-(1/2 : ℝ))*min 2 ((X+Y)/X)*
            s^(a+1/2-loss)/(U^h+Y)^2)+W^(2*n-2)*(U^(-(1/2 : ℝ))*min 2 ((X+Y)/X)*
            s^(-1-loss)/(U^h+Y)^2)))
        rw [hcap,← hWpow]
        rw [show s^(a+1/2-loss) = (s^(a+3/2-loss)*s^(a+1))/X from
          (eq_div_iff hX.ne').2 (by rw [hEa]; ring)]
        rw [show s^(-1-loss) = (s^(a+3/2-loss)*s^(-(1/2 : ℝ)))/X from
          (eq_div_iff hX.ne').2 (by rw [hpow]; ring)]
        field_simp [hX.ne',hD.ne']
        <;> ring
      · rw [ite_eq_right sat,mul_zero]
        have hcap : 0 ≤ min 2 ((X+Y)/X) := le_min (by norm_num)
          (div_nonneg (add_nonneg hX.le hY) hX.le)
        dsimp only [E,F2]
        change 0 ≤ B^(-(1/2 : ℝ))*(W^(-(n/h))*(W^(n-1)*(U^(-(1/2 : ℝ))*min 2 ((X+Y)/X)*
            s^(a+1/2-loss)/(U^h+Y)^2)+W^(2*n-2)*(U^(-(1/2 : ℝ))*min 2 ((X+Y)/X)*
            s^(-1-loss)/(U^h+Y)^2)))
        positivity
    change damping t*(s^(-(2 : ℝ)) + s^(-(1/2 : ℝ))*W^(-3*n)*min 1 ((Y/X)^2) +
        if Y < X then X⁻¹^2*(B*W^(2*n/h))^(-(1/2 : ℝ))*W^(n-1)*
          (s^(a+1)+s^(-(1/2 : ℝ))*W^(n-1)) else 0) ≤ _
    rw [mul_add,mul_add,h0,h1]
    exact add_le_add_right h2 _
  have cmid : ContinuousOn (fun t => W^(-3*n)*F1 t) (Icc u b) := continuousOn_const.mul cF1
  have cend : ContinuousOn (fun t => B^(-(1/2 : ℝ))*E t) (Icc u b) := continuousOn_const.mul cE
  have csum : ContinuousOn (fun t => F0 t+W^(-3*n)*F1 t) (Icc u b) := cF0.add cmid
  calc
    _ ≤ ∫ t in u..b, F0 t+W^(-3*n)*F1 t+B^(-(1/2 : ℝ))*E t :=
      intervalIntegral.integral_mono_on hub (cf.intervalIntegrable_of_Icc hub)
        (((cF0.add cmid).add cend).intervalIntegrable_of_Icc hub)
        (fun t ht => (hF t ht).trans (hpoint t ht))
    _ = (∫ t in u..b, F0 t)+W^(-3*n)*(∫ t in u..b, F1 t)+
        B^(-(1/2 : ℝ))*(∫ t in u..b, E t) := by
      rw [intervalIntegral.integral_add (csum.intervalIntegrable_of_Icc hub)
        (cend.intervalIntegrable_of_Icc hub),intervalIntegral.integral_add
        (cF0.intervalIntegrable_of_Icc hub) (cmid.intervalIntegrable_of_Icc hub)]
      simp only [intervalIntegral.integral_const_mul]
    _ ≤ _ := (add_le_add (add_le_add hm0 hm1)
      (mul_le_mul_of_nonneg_left hmE (by positivity))).trans_eq (by ring)

end CriticalCollapse.RiiEps.FirstStripD2
