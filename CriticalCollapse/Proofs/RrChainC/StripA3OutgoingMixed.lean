module

public import CriticalCollapse.Proofs.RrChainC.StripA3ScalarIntegrals

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set MeasureTheory

/-- Graph node STRIP2-B (STRIP2-CLOSE §2.7(e1)): weighted
integration of the outgoing approximate-scalar square, retaining the
terminal T power and both outgoing contributions. -/
theorem strip2B_A3OutgoingSquareIntegral {T U W a q C : ℝ}
    (hT : 0 < T) (hTU : T ≤ U) (hW : 0 < W) (ha : 0 < a)
    (hq : 0 ≤ q) (hC : 0 ≤ C) {g : ℝ × ℝ → ℝ}
    (hg : ContinuousOn g (Icc (-U) (-T) ×ˢ Icc (-W) 0))
    (hgb : ∀ z ∈ Icc (-U) (-T) ×ˢ Icc (-W) 0,
      g z^2 ≤ C*|z.1|^(-1 : ℝ)*(T^(2*a+3)+|z.2|^q)) :
    (∫ s in -U..-T, ∫ t in -W..0, |s|^(-a)*g (s,t)^2) ≤
      C*(T^(-a)/a)*(W*T^(2*a+3)+W^(q+1)/(q+1)) := by
  have hab : -U ≤ -T := neg_le_neg hTU
  have hcd : -W ≤ (0 : ℝ) := neg_nonpos.mpr hW.le
  let R := Icc (-U) (-T) ×ˢ Icc (-W) 0
  have hc (p : ℝ) : ContinuousOn (fun z : ℝ × ℝ => |z.1|^p) R :=
    continuous_fst.abs.continuousOn.rpow_const
      (fun z hz => Or.inl (abs_pos.mpr (hz.1.2.trans_lt (neg_neg_of_pos hT)).ne).ne')
  have hvc : Continuous (fun t : ℝ => |t|^q) :=
    (Real.continuous_rpow_const hq).comp continuous_abs
  have hQ : ContinuousOn (fun z : ℝ × ℝ => T^(2*a+3)+|z.2|^q) R :=
    continuousOn_const.add (hvc.comp continuous_snd).continuousOn
  have hleft := (hc (-a)).mul (hg.pow 2)
  have hright : ContinuousOn (fun z : ℝ × ℝ =>
      C*|z.1|^(-a-1)*(T^(2*a+3)+|z.2|^q)) R :=
    ((hc (-a-1)).const_mul C).mul hQ
  have hi := intervalIntegral.integral_mono_on (μ := volume) hab
    ((strip2B_outerIntervalIntegrable hab hcd hleft).1)
    ((strip2B_outerIntervalIntegrable hab hcd hright).1) (fun s hs => by
      have hmap : ∀ t ∈ Icc (-W) 0, (s,t) ∈ R := fun t ht => ⟨hs,ht⟩
      apply intervalIntegral.integral_mono_on hcd
        ((hleft.comp (continuous_const.prodMk continuous_id).continuousOn hmap).intervalIntegrable_of_Icc hcd)
        ((hright.comp (continuous_const.prodMk continuous_id).continuousOn hmap).intervalIntegrable_of_Icc hcd)
      intro t ht
      change |s|^(-a)*g (s,t)^2 ≤ C*|s|^(-a-1)*(T^(2*a+3)+|t|^q)
      have hS : 0 < |s| := abs_pos.mpr (hs.2.trans_lt (neg_neg_of_pos hT)).ne
      have hh := mul_le_mul_of_nonneg_left (hgb (s,t) ⟨hs,ht⟩)
        (Real.rpow_nonneg hS.le (-a))
      have he : |s|^(-a)*(C*|s|^(-1 : ℝ)*(T^(2*a+3)+|t|^q)) =
          C*|s|^(-a-1)*(T^(2*a+3)+|t|^q) := by
        rw [show -a-1 = -a+(-1) by ring,Real.rpow_add hS]
        ring
      exact hh.trans_eq he)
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
      C*|s|^(-a-1)*(T^(2*a+3)+|t|^q)) =
      C*|s|^(-a-1)*(W*T^(2*a+3)+W^(q+1)/(q+1)) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add intervalIntegrable_const (hvc.intervalIntegrable (-W) 0),
      intervalIntegral.integral_const,hVI]
    simp only [zero_sub,neg_neg,smul_eq_mul]
  simp only [Pi.mul_apply,Pi.pow_apply] at hi
  simp_rw [hinner] at hi
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul] at hi
  exact hi.trans (by
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (strip2B_incomingSingularPower hT hTU ha) hC)
      (show 0 ≤ W*T^(2*a+3)+W^(q+1)/(q+1) by positivity)
    exact hh)

/-- Graph node STRIP2-B (STRIP2-CLOSE §2.7(e1)): the corrected
source width balance produces a full T squared after combining the
outgoing square with the A2 slice width. This avoids the faulty
printed margin in the original bootstrap argument. -/
theorem strip2B_A3OutgoingWidth {T U W a q rho K : ℝ}
    (hT : 0 < T) (hTU : T ≤ U) (hU1 : U ≤ 1) (hW : 0 < W)
    (ha : 0 ≤ a) (hq : 0 ≤ q) (hrho : 0 ≤ rho) (hK : 0 ≤ K)
    (hbalance : rho*(q+2) = a+2) (hwidth : W ≤ K*T^rho) :
    W*T^(-a)*(W*T^(2*a+3)+W^(q+1)/(q+1)) ≤
      (K^2+K^(q+2))*U^2 := by
  have hT1 : T ≤ 1 := hTU.trans hU1
  have hlead : W*T^(-a)*(W*T^(2*a+3)) ≤ K^2*T^2 := by
    have hsq := (sq_le_sq₀ hW.le (by positivity)).mpr hwidth
    have he : W*T^(-a)*(W*T^(2*a+3)) = W^2*T^(a+3) := by
      have hp : T^(-a)*T^(2*a+3) = T^(a+3) := by
        rw [← Real.rpow_add hT]
        congr 1
        ring
      calc
        _ = W^2*(T^(-a)*T^(2*a+3)) := by ring
        _ = _ := by rw [hp]
    rw [he]
    calc
      _ ≤ (K*T^rho)^2*T^(a+3) := mul_le_mul_of_nonneg_right hsq (by positivity)
      _ = K^2*T^(2*rho+a+3) := by
        rw [mul_pow,← Real.rpow_mul_natCast hT.le,mul_assoc,← Real.rpow_add hT]
        congr 2
        ring
      _ ≤ _ := by
        have hp := Real.rpow_le_rpow_of_exponent_ge hT hT1
          (show (2 : ℝ) ≤ 2*rho+a+3 by linarith)
        simpa only [Real.rpow_two] using mul_le_mul_of_nonneg_left hp (sq_nonneg K)
  have htail : W*T^(-a)*(W^(q+1)/(q+1)) ≤ K^(q+2)*T^2 := by
    calc
      _ ≤ W*T^(-a)*W^(q+1) := mul_le_mul_of_nonneg_left
        (div_le_self (Real.rpow_nonneg hW.le _) (by linarith)) (by positivity)
      _ = W^(q+2)*T^(-a) := by
        have hp : W*W^(q+1) = W^(q+2) := by
          conv_lhs => lhs; rw [← Real.rpow_one W]
          rw [← Real.rpow_add hW]
          congr 1
          ring
        calc
          _ = (W*W^(q+1))*T^(-a) := by ring
          _ = _ := by rw [hp]
      _ ≤ (K*T^rho)^(q+2)*T^(-a) := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hW.le hwidth (by linarith)) (by positivity)
      _ = K^(q+2)*T^2 := by
        rw [Real.mul_rpow hK (Real.rpow_nonneg hT.le _),← Real.rpow_mul hT.le]
        calc
          _ = K^(q+2)*(T^(rho*(q+2))*T^(-a)) := by ring
          _ = _ := by
            rw [← Real.rpow_add hT,hbalance,show a+2+-a = (2 : ℝ) by ring,
              Real.rpow_two]
  have hsum : W*T^(-a)*(W*T^(2*a+3)+W^(q+1)/(q+1)) ≤
      (K^2+K^(q+2))*T^2 := by nlinarith only [hlead,htail]
  exact hsum.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hT.le hTU 2) (by positivity))

/-- Graph node STRIP2-B (STRIP2-CLOSE §2.7(e1)): the complete
error-u/approximate-V row has corrected uniform power delta2/2+1,
with its coefficient fixed independently of T,U,W. Convergence is
derived from continuity on the closed bootstrap rectangle. -/
theorem strip2B_A3OutgoingScalarMixed {T U W a q rho K C M d : ℝ}
    (hT : 0 < T) (hTU : T ≤ U) (hU1 : U ≤ 1) (hW : 0 < W)
    (ha : 0 < a) (hq : 0 ≤ q) (hrho : 0 ≤ rho)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hbalance : rho*(q+2) = a+2) (hwidth : W ≤ K*T^rho)
    {f g : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-U) (-T) ×ˢ Icc (-W) 0))
    (hg : ContinuousOn g (Icc (-U) (-T) ×ˢ Icc (-W) 0))
    (hA : ∀ t ∈ Icc (-W) 0, (∫ s in -U..-T, |s|^a*f (s,t)^2) ≤ M*U^d)
    (hgb : ∀ z ∈ Icc (-U) (-T) ×ˢ Icc (-W) 0,
      g z^2 ≤ C*|z.1|^(-1 : ℝ)*(T^(2*a+3)+|z.2|^q)) :
    (∫ s in -U..-T, ∫ t in -W..0, |f (s,t)| *|g (s,t)|) ≤
      Real.sqrt (C*M/a*(K^2+K^(q+2)))*U^(d/2+1) := by
  have hU : 0 < U := hT.trans_le hTU
  have hab : -U ≤ -T := neg_le_neg hTU
  have hcd : -W ≤ (0 : ℝ) := neg_nonpos.mpr hW.le
  have hfirst := strip2B_integratedSliceEnergy hab (neg_neg_of_pos hT) hcd hf hA
  simp only [zero_sub,neg_neg] at hfirst
  have hsecond := strip2B_A3OutgoingSquareIntegral hT hTU hW ha hq hC hg hgb
  have hh := strip2B_weightedMixedIntegral (a := a) hab (neg_neg_of_pos hT) hcd hf hg
  have hb := hh.trans (mul_le_mul (Real.sqrt_le_sqrt hfirst) (Real.sqrt_le_sqrt hsecond)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hprod : (W*(M*U^d))*(C*(T^(-a)/a)*(W*T^(2*a+3)+W^(q+1)/(q+1))) ≤
      (C*M/a*(K^2+K^(q+2)))*U^(d+2) := by
    calc
      _ = (C*M/a*U^d)*(W*T^(-a)*(W*T^(2*a+3)+W^(q+1)/(q+1))) := by ring
      _ ≤ (C*M/a*U^d)*((K^2+K^(q+2))*U^2) :=
        mul_le_mul_of_nonneg_left
          (strip2B_A3OutgoingWidth hT hTU hU1 hW ha.le hq hrho hK hbalance hwidth)
          (by positivity)
      _ = _ := by rw [Real.rpow_add hU,Real.rpow_two]; ring
  rw [← Real.sqrt_mul (show 0 ≤ W*(M*U^d) by positivity)] at hb
  refine hb.trans ((Real.sqrt_le_sqrt hprod).trans_eq ?_)
  have hroot : Real.sqrt (U^(d+2)) = U^(d/2+1) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hU.le]
    congr 1
    ring
  rw [Real.sqrt_mul (show 0 ≤ C*M/a*(K^2+K^(q+2)) by positivity),hroot]

end CriticalCollapse.RrChainC
