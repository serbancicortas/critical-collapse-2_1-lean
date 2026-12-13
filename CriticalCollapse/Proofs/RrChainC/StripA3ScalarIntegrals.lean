module

public import CriticalCollapse.Proofs.RrChainC.StripTransversalBounds
public import CriticalCollapse.Proofs.RrChainC.StripA3NonlinearBounds

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set MeasureTheory

/-- Graph node STRIP2-B (STRIP2-CLOSE §2.7(e1)): the singular
incoming power is bounded at the terminal cone, with its exact factor
1/a. This retains the small outgoing-data scale until width absorption. -/
theorem strip2B_incomingSingularPower {T U a : ℝ}
    (hT : 0 < T) (hTU : T ≤ U) (ha : 0 < a) :
    (∫ s in -U..-T, |s|^(-a-1)) ≤ T^(-a)/a := by
  have hab : -U ≤ -T := neg_le_neg hTU
  have heq : (∫ s in -U..-T, |s|^(-a-1)) = ∫ s in T..U, s^(-a-1) := by
    calc
      _ = ∫ s in -U..-T, (-s)^(-a-1) := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le hab] at hs
        change |s|^(-a-1) = (-s)^(-a-1)
        rw [abs_of_neg (hs.2.trans_lt (neg_neg_of_pos hT))]
      _ = _ := by
        simpa only [neg_neg] using
          (intervalIntegral.integral_comp_neg (a := -U) (b := -T)
            (fun s : ℝ => s^(-a-1)))
  have hzero : (0 : ℝ) ∉ uIcc T U := by
    rw [uIcc_of_le hTU]
    intro h
    linarith [h.1]
  rw [heq,integral_rpow (Or.inr ⟨by linarith,hzero⟩),
    show -a-1+1 = -a by ring]
  have hnum : 0 ≤ U^(-a) := Real.rpow_nonneg (hT.trans_le hTU).le _
  apply (le_div_iff₀ ha).mpr
  have he : (U^(-a)-T^(-a))/(-a)*a = T^(-a)-U^(-a) := by
    field_simp
    ring
  rw [he]
  linarith

/-- Graph node STRIP2-B (STRIP2-CLOSE §2.7(e2)): the logarithmic
incoming volume is absorbed by the source strip width. A positive
power majorant proves the bound without a terminal logarithm in the
coefficient, uniformly as the outgoing cone approaches zero. -/
theorem strip2B_widthInverseIntegral {T U W rho K : ℝ}
    (hT : 0 < T) (hTU : T ≤ U) (hU1 : U ≤ 1)
    (hrho : 0 < rho) (hK : 0 ≤ K)
    (hwidth : W ≤ K*T^rho) :
    W*(∫ s in -U..-T, |s|^(-1 : ℝ)) ≤ (2*K/rho)*U^(rho/2) := by
  have hU : 0 < U := hT.trans_le hTU
  have hab : -U ≤ -T := neg_le_neg hTU
  have hc (p : ℝ) : ContinuousOn (fun s : ℝ => |s|^p) (Icc (-U) (-T)) :=
    continuous_abs.continuousOn.rpow_const
      (fun s hs => Or.inl (abs_pos.mpr (hs.2.trans_lt (neg_neg_of_pos hT)).ne).ne')
  have hi : (∫ s in -U..-T, |s|^(-1 : ℝ)) ≤
      T^(-rho/2)*(U^(rho/2)/(rho/2)) := by
    calc
      _ ≤ ∫ s in -U..-T, T^(-rho/2)*|s|^(rho/2-1) := by
        apply intervalIntegral.integral_mono_on hab
          ((hc (-1)).intervalIntegrable_of_Icc hab)
          (((hc (rho/2-1)).const_mul _).intervalIntegrable_of_Icc hab)
        intro s hs
        have hS : 0 < |s| := abs_pos.mpr (hs.2.trans_lt (neg_neg_of_pos hT)).ne
        have hTS : T ≤ |s| := by
          rw [abs_of_neg (hs.2.trans_lt (neg_neg_of_pos hT))]
          linarith [hs.2]
        have hh := Real.rpow_le_rpow_of_nonpos hT hTS
          (show -rho/2 ≤ 0 by linarith)
        have he : |s|^(-1 : ℝ) = |s|^(-rho/2)*|s|^(rho/2-1) := by
          rw [← Real.rpow_add hS]
          congr 1
          ring
        rw [he]
        exact mul_le_mul_of_nonneg_right hh (by positivity)
      _ = T^(-rho/2)*(∫ s in -U..-T, |s|^(rho/2-1)) :=
        intervalIntegral.integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (strip2B_incomingPowerIntegral hT hTU (by linarith : 0 < rho/2)) (by positivity)
  have hi0 : 0 ≤ ∫ s in -U..-T, |s|^(-1 : ℝ) :=
    intervalIntegral.integral_nonneg hab (fun _ _ => by positivity)
  have hpow : T^rho*T^(-rho/2) = T^(rho/2) := by
    rw [← Real.rpow_add hT]
    congr 1
    ring
  calc
    _ ≤ (K*T^rho)*(T^(-rho/2)*(U^(rho/2)/(rho/2))) :=
      mul_le_mul hwidth hi hi0 (by positivity)
    _ = (2*K/rho)*T^(rho/2)*U^(rho/2) := by
      calc
        _ = K*(T^rho*T^(-rho/2))*(U^(rho/2)/(rho/2)) := by ring
        _ = _ := by rw [hpow]; ring
    _ ≤ (2*K/rho)*U^(rho/2) := by
      have ht1 := Real.rpow_le_one hT.le (hTU.trans hU1) (by linarith : 0 ≤ rho/2)
      have hcoef : 0 ≤ 2*K/rho := by positivity
      nlinarith only [mul_le_mul_of_nonneg_left ht1
        (mul_nonneg hcoef (Real.rpow_nonneg hU.le (rho/2)))]

/-- Graph node STRIP2-B (STRIP2-CLOSE §2.7(e2)): H1 dissipation
controls the approximate-u/error-V row with exponent delta1/2+rho/4.
The pointwise approximate-u bound is a generic analysis input here;
its source-data instantiation remains part of the full node proof. -/
theorem strip2B_A3IncomingScalarMixed {T U W rho K M d C : ℝ}
    (hT : 0 < T) (hTU : T ≤ U) (hU1 : U ≤ 1) (hW : 0 ≤ W)
    (hrho : 0 < rho) (hK : 0 ≤ K) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hwidth : W ≤ K*T^rho) {f g : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-U) (-T) ×ˢ Icc (-W) 0))
    (hg : ContinuousOn g (Icc (-U) (-T) ×ˢ Icc (-W) 0))
    (hfb : ∀ z ∈ Icc (-U) (-T) ×ˢ Icc (-W) 0, |f z| ≤ C*|z.1|^(-1 : ℝ))
    (hD : (∫ s in -U..-T, ∫ t in -W..0, |s|^(-1 : ℝ)*g (s,t)^2) ≤ M*U^d) :
    (∫ s in -U..-T, ∫ t in -W..0, |f (s,t)| *|g (s,t)|) ≤
      Real.sqrt (C^2*(2*K/rho)*M)*U^(d/2+rho/4) := by
  have hab : -U ≤ -T := neg_le_neg hTU
  have hcd : -W ≤ 0 := neg_nonpos.mpr hW
  have hU : 0 < U := hT.trans_le hTU
  let R := Icc (-U) (-T) ×ˢ Icc (-W) 0
  have hc (p : ℝ) : ContinuousOn (fun z : ℝ × ℝ => |z.1|^p) R :=
    continuous_fst.abs.continuousOn.rpow_const
      (fun z hz => Or.inl (abs_pos.mpr (hz.1.2.trans_lt (neg_neg_of_pos hT)).ne).ne')
  have hleft := (hc 1).mul (hf.pow 2)
  have hright := (hc (-1)).const_mul (C^2)
  have hfirst : (∫ s in -U..-T, ∫ t in -W..0, |s| *f (s,t)^2) ≤
      C^2*(2*K/rho)*U^(rho/2) := by
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hab
      ((strip2B_outerIntervalIntegrable hab hcd hleft).1)
      ((strip2B_outerIntervalIntegrable hab hcd hright).1) (fun s hs => by
        have hmap : ∀ t ∈ Icc (-W) 0, (s,t) ∈ R := fun t ht => ⟨hs,ht⟩
        apply intervalIntegral.integral_mono_on hcd
          ((hleft.comp (continuous_const.prodMk continuous_id).continuousOn hmap).intervalIntegrable_of_Icc hcd)
          ((hright.comp (continuous_const.prodMk continuous_id).continuousOn hmap).intervalIntegrable_of_Icc hcd)
        intro t ht
        change |s|^(1 : ℝ)*f (s,t)^2 ≤ C^2*|s|^(-1 : ℝ)
        rw [Real.rpow_one]
        have hS : 0 < |s| := abs_pos.mpr (hs.2.trans_lt (neg_neg_of_pos hT)).ne
        have hb := (sq_le_sq₀ (abs_nonneg (f (s,t))) (by positivity)).mpr (hfb (s,t) ⟨hs,ht⟩)
        simp only [sq_abs,mul_pow] at hb
        have hh := mul_le_mul_of_nonneg_left hb (abs_nonneg s)
        have he : |s| *(C^2*(|s|^(-1 : ℝ))^2) = C^2*|s|^(-1 : ℝ) := by
          rw [Real.rpow_neg_one]
          field_simp
        simpa only [he] using hh)
    have he : (∫ s in -U..-T, ∫ t in -W..0, C^2*|s|^(-1 : ℝ)) =
        C^2*(W*(∫ s in -U..-T, |s|^(-1 : ℝ))) := by
      simp only [intervalIntegral.integral_const,smul_eq_mul,zero_sub,neg_neg]
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
      ring
    simp only [Real.rpow_one] at hmono
    rw [he] at hmono
    exact hmono.trans (by
      have hh := mul_le_mul_of_nonneg_left
        (strip2B_widthInverseIntegral hT hTU hU1 hrho hK hwidth) (sq_nonneg C)
      nlinarith only [hh])
  have hh := strip2B_weightedMixedIntegral (a := 1) hab (neg_neg_of_pos hT) hcd hf hg
  simp only [Real.rpow_one] at hh
  have hb := mul_le_mul (Real.sqrt_le_sqrt hfirst) (Real.sqrt_le_sqrt hD)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  refine hh.trans (hb.trans_eq ?_)
  rw [← Real.sqrt_mul (show 0 ≤ C^2*(2*K/rho)*U^(rho/2) by positivity)]
  have he : (C^2*(2*K/rho)*U^(rho/2))*(M*U^d) =
      (C^2*(2*K/rho)*M)*U^(rho/2+d) := by rw [Real.rpow_add hU]; ring
  have hroot : Real.sqrt (U^(rho/2+d)) = U^(d/2+rho/4) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hU.le]
    congr 1
    ring
  rw [he,Real.sqrt_mul (show 0 ≤ C^2*(2*K/rho)*M by positivity),hroot]

end CriticalCollapse.RrChainC
