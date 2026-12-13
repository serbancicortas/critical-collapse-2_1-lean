module

public import CriticalCollapse.Proofs.RiiEps.RealBulkIntegrals

@[expose] public section

namespace CriticalCollapse.RiiEps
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

end CriticalCollapse.RiiEps
