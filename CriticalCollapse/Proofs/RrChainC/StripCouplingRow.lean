module

public import CriticalCollapse.Proofs.RrChainC.StripMixedEnergy

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set MeasureTheory

/-- Graph node STRIP2-B (STRIP2-CLOSE §2.5, corrected A1
coupling row): the width term in r_V is retained and absorbed only
using W ≤ K T^rho. The resulting incoming exponent is a+3-2rho. -/
theorem strip2B_couplingCoefficient {T U x W a m rho K : ℝ}
    (hT : 0 < T) (hTx : T ≤ x) (hxU : x ≤ U) (hU1 : U ≤ 1)
    (hW : 0 ≤ W) (hm : 0 ≤ m) (hrho : 0 ≤ rho)
    (hpower : 0 ≤ a+2-rho) (hbeta : 0 ≤ a+3-2*rho)
    (hbalance : rho*(m+1) = a+2) (hK : 0 ≤ K)
    (hwidth : W ≤ K*T^rho) :
    (x^(a+2)+W^m)^2/x ≤ (1+K^m)^2*U^(a+3-2*rho)*x^a := by
  have hx : 0 < x := hT.trans_le hTx
  have hU : 0 < U := hx.trans_le hxU
  have hwm : W^m ≤ K^m*x^(a+2-rho) := by
    calc
      _ ≤ (K*T^rho)^m := Real.rpow_le_rpow hW hwidth hm
      _ = K^m*T^(rho*m) := by
        rw [Real.mul_rpow hK (Real.rpow_nonneg hT.le _),← Real.rpow_mul hT.le]
      _ = K^m*T^(a+2-rho) := by congr 2; nlinarith only [hbalance]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hT.le hTx hpower)
        (Real.rpow_nonneg hK _)
  have hsum : x^(a+2)+W^m ≤ (1+K^m)*x^(a+2-rho) := by
    have hp := Real.rpow_le_rpow_of_exponent_ge hx (hxU.trans hU1)
      (show a+2-rho ≤ a+2 by linarith)
    nlinarith only [hp,hwm]
  have hsq := (sq_le_sq₀ (by positivity : 0 ≤ x^(a+2)+W^m)
    (by positivity : 0 ≤ (1+K^m)*x^(a+2-rho))).mpr hsum
  have hid : (x^(a+2-rho))^2/x = x^(a+3-2*rho)*x^a := by
    rw [← Real.rpow_mul_natCast hx.le,← Real.rpow_sub_one hx.ne',← Real.rpow_add hx]
    congr 1
    ring
  calc
    _ ≤ ((1+K^m)*x^(a+2-rho))^2/x := div_le_div_of_nonneg_right hsq hx.le
    _ = (1+K^m)^2*(x^(a+3-2*rho)*x^a) := by rw [mul_pow,← hid]; ring
    _ ≤ _ := by
      have hp := Real.rpow_le_rpow hx.le hxU hbeta
      have hh := mul_le_mul_of_nonneg_left hp
        (show 0 ≤ (1+K^m)^2*x^a by positivity)
      nlinarith only [hh]

/-- Graph node STRIP2-B (STRIP2-CLOSE §2.5, corrected A1
coupling row): integrate the full r_V coefficient against the A2
bootstrap energy. The common coefficient precedes all cone scales;
the resulting power is delta2+a+3-rho, as in the corrected source table. -/
theorem strip2B_couplingIntegral {T U W a m rho K M delta : ℝ}
    (hT : 0 < T) (hTU : T ≤ U) (hU1 : U ≤ 1) (hW : 0 < W)
    (hm : 0 ≤ m) (hrho : 0 ≤ rho)
    (hpower : 0 ≤ a+2-rho) (hbeta : 0 ≤ a+3-2*rho)
    (hbalance : rho*(m+1) = a+2) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hwidth : W ≤ K*T^rho) {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-U) (-T) ×ˢ Icc (-W) 0))
    (henergy : ∀ t ∈ Icc (-W) 0,
      (∫ s in -U..-T, |s|^a*f (s,t)^2) ≤ M*U^delta) :
    (∫ s in -U..-T, ∫ t in -W..0,
      (|s|^(a+2)+W^m)^2/|s| *f (s,t)^2) ≤
      (K*(1+K^m)^2)*M*U^(delta+a+3-rho) := by
  have hU : 0 < U := hT.trans_le hTU
  have hu : -U ≤ -T := neg_le_neg hTU
  have hV : -W ≤ (0 : ℝ) := neg_nonpos.mpr hW.le
  let R := Icc (-U) (-T) ×ˢ Icc (-W) 0
  have hpos : ∀ q ∈ R, 0 < |q.1| :=
    fun q hq => abs_pos.mpr (hq.1.2.trans_lt (neg_neg_of_pos hT)).ne
  have hc (z : ℝ) : ContinuousOn (fun q : ℝ × ℝ => |q.1|^z) R :=
    continuous_fst.abs.continuousOn.rpow_const (fun q hq => Or.inl (hpos q hq).ne')
  let B := (1+K^m)^2*U^(a+3-2*rho)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hleft : ContinuousOn (fun q : ℝ × ℝ =>
      (|q.1|^(a+2)+W^m)^2/|q.1| *f q^2) R :=
    ((((hc (a+2)).add continuousOn_const).pow 2).div
      continuous_fst.abs.continuousOn (fun q hq => (hpos q hq).ne')).mul (hf.pow 2)
  have hright : ContinuousOn (fun q : ℝ × ℝ => B*(|q.1|^a*f q^2)) R :=
    ((hc a).mul (hf.pow 2)).const_mul B
  have hpoint : ∀ q ∈ R,
      (|q.1|^(a+2)+W^m)^2/|q.1| *f q^2 ≤ B*(|q.1|^a*f q^2) := by
    intro q hq
    have hTx : T ≤ |q.1| := by
      rw [abs_of_neg (hq.1.2.trans_lt (neg_neg_of_pos hT))]
      linarith only [hq.1.2]
    have hxU : |q.1| ≤ U := by
      rw [abs_of_neg (hq.1.2.trans_lt (neg_neg_of_pos hT))]
      linarith only [hq.1.1]
    have hh := mul_le_mul_of_nonneg_right
      (strip2B_couplingCoefficient hT hTx hxU hU1 hW.le hm hrho hpower hbeta
        hbalance hK hwidth) (sq_nonneg (f q))
    exact hh.trans_eq (by dsimp [B]; ring)
  have hLi := (strip2B_outerIntervalIntegrable hu hV hleft).1
  have hRi := (strip2B_outerIntervalIntegrable hu hV hright).1
  have hbound := intervalIntegral.integral_mono_on (μ := volume) hu hLi hRi
    (fun s hs => by
      have hmap : ∀ t ∈ Icc (-W) 0, (s,t) ∈ R := fun t ht => ⟨hs,ht⟩
      exact intervalIntegral.integral_mono_on hV
        ((hleft.comp (continuous_const.prodMk continuous_id).continuousOn hmap).intervalIntegrable_of_Icc hV)
        ((hright.comp (continuous_const.prodMk continuous_id).continuousOn hmap).intervalIntegrable_of_Icc hV)
        (fun t ht => hpoint (s,t) (hmap t ht)))
  simp only [intervalIntegral.integral_const_mul] at hbound
  have hslice := strip2B_integratedSliceEnergy hu (neg_neg_of_pos hT) hV hf henergy
  simp only [zero_sub,neg_neg] at hslice
  have hWU : W ≤ K*U^rho := hwidth.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hT.le hTU hrho) hK)
  calc
    _ ≤ B*(∫ s in -U..-T, ∫ t in -W..0, |s|^a*f (s,t)^2)  := by
      simpa only [intervalIntegral.integral_const_mul] using hbound
    _ ≤ B*(W*(M*U^delta)) := mul_le_mul_of_nonneg_left hslice hB
    _ ≤ B*((K*U^rho)*(M*U^delta)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hWU (by positivity)) hB
    _ = _ := by
      dsimp [B]
      calc
        _ = (K*(1+K^m)^2)*M*((U^(a+3-2*rho)*U^rho)*U^delta) := by ring
        _ = _ := by rw [← Real.rpow_add hU,← Real.rpow_add hU]; congr 2; ring

end CriticalCollapse.RrChainC
