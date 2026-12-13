module

public import CriticalCollapse.Proofs.RrChainC.StripA3ScalarIntegrals

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set MeasureTheory

/-- Graph node STRIP2-B (STRIP2-CLOSE §2.7(e), approximate-scalar
product row): direct integration retains both outgoing data powers
and the terminal square root. The source approximate-u and
approximate-V bounds are analysis inputs, not graph predecessors. -/
theorem strip2B_A3ApproximateProductIntegral {T U W a q C1 C2 : ℝ}
    (hT : 0 < T) (hTU : T ≤ U) (hW : 0 < W) (hq : 0 ≤ q)
    (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) {f g : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-U) (-T) ×ˢ Icc (-W) 0))
    (hg : ContinuousOn g (Icc (-U) (-T) ×ˢ Icc (-W) 0))
    (hfb : ∀ z ∈ Icc (-U) (-T) ×ˢ Icc (-W) 0, |f z| ≤ C1*|z.1|^(-1 : ℝ))
    (hgb : ∀ z ∈ Icc (-U) (-T) ×ˢ Icc (-W) 0,
      |g z| ≤ C2*|z.1|^(-(1/2 : ℝ))*(T^(a+3/2)+|z.2|^q)) :
    (∫ s in -U..-T, ∫ t in -W..0, |f (s,t)| *|g (s,t)|) ≤
      2*C1*C2*T^(-(1/2 : ℝ))*(W*T^(a+3/2)+W^(q+1)/(q+1)) := by
  have hab : -U ≤ -T := neg_le_neg hTU
  have hcd : -W ≤ (0 : ℝ) := neg_nonpos.mpr hW.le
  let R := Icc (-U) (-T) ×ˢ Icc (-W) 0
  have hc (p : ℝ) : ContinuousOn (fun z : ℝ × ℝ => |z.1|^p) R :=
    continuous_fst.abs.continuousOn.rpow_const
      (fun z hz => Or.inl (abs_pos.mpr (hz.1.2.trans_lt (neg_neg_of_pos hT)).ne).ne')
  have hvc : Continuous (fun t : ℝ => |t|^q) :=
    (Real.continuous_rpow_const hq).comp continuous_abs
  have hleft := hf.abs.mul hg.abs
  have hright : ContinuousOn (fun z : ℝ × ℝ =>
      C1*C2*|z.1|^(-(3/2 : ℝ))*(T^(a+3/2)+|z.2|^q)) R :=
    ((hc (-(3/2 : ℝ))).const_mul (C1*C2)).mul
      (continuousOn_const.add (hvc.comp continuous_snd).continuousOn)
  have hi := intervalIntegral.integral_mono_on (μ := volume) hab
    ((strip2B_outerIntervalIntegrable hab hcd hleft).1)
    ((strip2B_outerIntervalIntegrable hab hcd hright).1) (fun s hs => by
      have hmap : ∀ t ∈ Icc (-W) 0, (s,t) ∈ R := fun t ht => ⟨hs,ht⟩
      apply intervalIntegral.integral_mono_on hcd
        ((hleft.comp (continuous_const.prodMk continuous_id).continuousOn hmap).intervalIntegrable_of_Icc hcd)
        ((hright.comp (continuous_const.prodMk continuous_id).continuousOn hmap).intervalIntegrable_of_Icc hcd)
      intro t ht
      change |f (s,t)| *|g (s,t)| ≤ C1*C2*|s|^(-(3/2 : ℝ))*(T^(a+3/2)+|t|^q)
      have hS : 0 < |s| := abs_pos.mpr (hs.2.trans_lt (neg_neg_of_pos hT)).ne
      have hb := mul_le_mul (hfb (s,t) ⟨hs,ht⟩) (hgb (s,t) ⟨hs,ht⟩)
        (abs_nonneg _) (mul_nonneg hC1 (Real.rpow_nonneg hS.le _))
      refine hb.trans_eq ?_
      rw [show -(3/2 : ℝ) = (-1 : ℝ)+(-(1/2 : ℝ)) by ring,Real.rpow_add hS]
      ring)
  have hVI : (∫ t in -W..0, |t|^q) = W^(q+1)/(q+1) := by
    calc
      _ = ∫ t in -W..0, (-t)^q := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hcd] at ht
        change |t|^q = (-t)^q
        rw [abs_of_nonpos ht.2]
      _ = ∫ t in 0..W, t^q := by
        simpa only [neg_zero,neg_neg] using
          (intervalIntegral.integral_comp_neg (a := -W) (b := 0) (fun t : ℝ => t^q))
      _ = _ := by
        rw [integral_rpow (Or.inl (by linarith : -1 < q)),
          Real.zero_rpow (by linarith : q+1 ≠ 0),sub_zero]
  have hinner (s : ℝ) : (∫ t in -W..0,
      C1*C2*|s|^(-(3/2 : ℝ))*(T^(a+3/2)+|t|^q)) =
      C1*C2*|s|^(-(3/2 : ℝ))*(W*T^(a+3/2)+W^(q+1)/(q+1)) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add intervalIntegrable_const (hvc.intervalIntegrable (-W) 0),
      intervalIntegral.integral_const,hVI]
    simp only [zero_sub,neg_neg,smul_eq_mul]
  simp only [Pi.mul_apply] at hi
  simp_rw [hinner] at hi
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul] at hi
  have hsing := strip2B_incomingSingularPower (a := (1/2 : ℝ)) hT hTU (by norm_num)
  norm_num only [show -(1/2 : ℝ)-1 = -(3/2 : ℝ) by ring] at hsing
  have hm := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsing (mul_nonneg hC1 hC2))
    (show 0 ≤ W*T^(a+3/2)+W^(q+1)/(q+1) by positivity)
  exact hi.trans (hm.trans_eq (by ring))

/-- Graph node STRIP2-B (STRIP2-CLOSE §2.7(e), approximate-scalar
product row): the exact source width balance yields the uniform
power (a+1)/2. Its coefficient precedes all terminal cone scales. -/
theorem strip2B_A3ApproximateProduct {T U W a q rho K C1 C2 : ℝ}
    (hT : 0 < T) (hTU : T ≤ U) (hU1 : U ≤ 1) (hW : 0 < W)
    (ha : 0 ≤ a) (hq : 0 ≤ q) (hrho : 0 ≤ rho)
    (hK : 0 ≤ K) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    (hbalance : rho*(q+1) = (a+2)/2) (hwidth : W ≤ K*T^rho)
    {f g : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-U) (-T) ×ˢ Icc (-W) 0))
    (hg : ContinuousOn g (Icc (-U) (-T) ×ˢ Icc (-W) 0))
    (hfb : ∀ z ∈ Icc (-U) (-T) ×ˢ Icc (-W) 0, |f z| ≤ C1*|z.1|^(-1 : ℝ))
    (hgb : ∀ z ∈ Icc (-U) (-T) ×ˢ Icc (-W) 0,
      |g z| ≤ C2*|z.1|^(-(1/2 : ℝ))*(T^(a+3/2)+|z.2|^q)) :
    (∫ s in -U..-T, ∫ t in -W..0, |f (s,t)| *|g (s,t)|) ≤
      2*C1*C2*(K+K^(q+1))*U^((a+1)/2) := by
  have hT1 : T ≤ 1 := hTU.trans hU1
  have hlead : T^(-(1/2 : ℝ))*(W*T^(a+3/2)) ≤ K*T^((a+1)/2) := by
    calc
      _ = W*T^(a+1) := by
        have hp : T^(-(1/2 : ℝ))*T^(a+3/2) = T^(a+1) := by
          rw [← Real.rpow_add hT]
          congr 1
          ring
        calc
          _ = W*(T^(-(1/2 : ℝ))*T^(a+3/2)) := by ring
          _ = _ := by rw [hp]
      _ ≤ (K*T^rho)*T^(a+1) := mul_le_mul_of_nonneg_right hwidth (by positivity)
      _ = K*T^(rho+a+1) := by rw [mul_assoc,← Real.rpow_add hT]; congr 2; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hT hT1 (by linarith)) hK
  have htail : T^(-(1/2 : ℝ))*(W^(q+1)/(q+1)) ≤ K^(q+1)*T^((a+1)/2) := by
    calc
      _ ≤ T^(-(1/2 : ℝ))*W^(q+1) := mul_le_mul_of_nonneg_left
        (div_le_self (Real.rpow_nonneg hW.le _) (by linarith)) (by positivity)
      _ ≤ T^(-(1/2 : ℝ))*(K*T^rho)^(q+1) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hW.le hwidth (by linarith)) (by positivity)
      _ = K^(q+1)*T^((a+1)/2) := by
        rw [Real.mul_rpow hK (Real.rpow_nonneg hT.le _),← Real.rpow_mul hT.le]
        calc
          _ = K^(q+1)*(T^(-(1/2 : ℝ))*T^(rho*(q+1))) := by ring
          _ = _ := by
            rw [← Real.rpow_add hT,hbalance]
            congr 2
            ring
  have hsum : T^(-(1/2 : ℝ))*(W*T^(a+3/2)+W^(q+1)/(q+1)) ≤
      (K+K^(q+1))*U^((a+1)/2) := by
    have hh : T^(-(1/2 : ℝ))*(W*T^(a+3/2)+W^(q+1)/(q+1)) ≤
        (K+K^(q+1))*T^((a+1)/2) := by nlinarith only [hlead,htail]
    exact hh.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hT.le hTU (by linarith)) (by positivity))
  have hh := strip2B_A3ApproximateProductIntegral hT hTU hW hq hC1 hC2 hf hg hfb hgb
  have hb := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 2*C1*C2 by positivity)
  exact hh.trans (by nlinarith only [hb])

end CriticalCollapse.RrChainC
