module

public import CriticalCollapse.Proofs.RiiEps.RealBulkIntegrals

@[expose] public section

namespace CriticalCollapse.RiiEps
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

end CriticalCollapse.RiiEps
