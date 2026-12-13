module

public import CriticalCollapse.Proofs.RrChainC.StripA3PastSquare
public import CriticalCollapse.Proofs.RrChainC.StripA3PastApproximate
public import CriticalCollapse.Proofs.RrChainC.StripA3PastIncoming

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set MeasureTheory

/-- Graph node STRIP2-B (STRIP2-CLOSE §2.7(e1)): the outgoing
mixed scalar row uses only the current characteristic rectangle and
retains the corrected width balance and terminal-scale power. -/
theorem strip2B_A3OutgoingPastScalarMixed {T U W V a q rho K C M d : ℝ}
    (hV : V ∈ Icc (-W) 0) (hT : 0 < T) (hTU : T ≤ U) (hU1 : U ≤ 1) (hW : 0 < W)
    (ha : 0 < a) (hq : 0 ≤ q) (hrho : 0 ≤ rho)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hbalance : rho*(q+2) = a+2) (hwidth : W ≤ K*T^rho)
    {f g : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-U) (-T) ×ˢ Icc (-W) V))
    (hg : ContinuousOn g (Icc (-U) (-T) ×ˢ Icc (-W) V))
    (hA : ∀ t ∈ Icc (-W) V, (∫ s in -U..-T, |s|^a*f (s,t)^2) ≤ M*U^d)
    (hgb : ∀ z ∈ Icc (-U) (-T) ×ˢ Icc (-W) V,
      g z^2 ≤ C*|z.1|^(-1 : ℝ)*(T^(2*a+3)+|z.2|^q)) :
    (∫ s in -U..-T, ∫ t in -W..V, |f (s,t)| *|g (s,t)|) ≤
      Real.sqrt (C*M/a*(K^2+K^(q+2)))*U^(d/2+1) := by
  have hU : 0 < U := hT.trans_le hTU
  have hab : -U ≤ -T := neg_le_neg hTU
  have hcd : -W ≤ (0 : ℝ) := neg_nonpos.mpr hW.le
  have hfirst0 := strip2B_integratedSliceEnergy hab (neg_neg_of_pos hT) hV.1 hf hA
  have hfirst : (∫ s in -U..-T, ∫ t in -W..V, |s|^a*f (s,t)^2) ≤ W*(M*U^d) :=
    hfirst0.trans (mul_le_mul_of_nonneg_right (by linarith only [hV.2]) (by positivity))
  have hsecond := strip2B_A3OutgoingPastSquareIntegral hV hT hTU hW ha hq hC hg hgb
  have hh := strip2B_weightedMixedIntegral (a := a) hab (neg_neg_of_pos hT) hV.1 hf hg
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

/-- Graph node STRIP2-B (STRIP2-CLOSE §2.7(e)): the approximate
scalar product on the local rectangle has its uniform source power. -/
theorem strip2B_A3ApproximatePastProduct {T U W V a q rho K C1 C2 : ℝ}
    (hV : V ∈ Icc (-W) 0) (hT : 0 < T) (hTU : T ≤ U) (hU1 : U ≤ 1) (hW : 0 < W)
    (ha : 0 ≤ a) (hq : 0 ≤ q) (hrho : 0 ≤ rho)
    (hK : 0 ≤ K) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    (hbalance : rho*(q+1) = (a+2)/2) (hwidth : W ≤ K*T^rho)
    {f g : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-U) (-T) ×ˢ Icc (-W) V))
    (hg : ContinuousOn g (Icc (-U) (-T) ×ˢ Icc (-W) V))
    (hfb : ∀ z ∈ Icc (-U) (-T) ×ˢ Icc (-W) V, |f z| ≤ C1*|z.1|^(-1 : ℝ))
    (hgb : ∀ z ∈ Icc (-U) (-T) ×ˢ Icc (-W) V,
      |g z| ≤ C2*|z.1|^(-(1/2 : ℝ))*(T^(a+3/2)+|z.2|^q)) :
    (∫ s in -U..-T, ∫ t in -W..V, |f (s,t)| *|g (s,t)|) ≤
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
  have hh := strip2B_A3ApproximatePastProductIntegral hV hT hTU hW hq hC1 hC2 hf hg hfb hgb
  have hb := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 2*C1*C2 by positivity)
  exact hh.trans (by nlinarith only [hb])

/-- Graph node STRIP2-B (STRIP2-CLOSE §2.7(e1)–(e3)): all four
scalar-product rows on the same available rectangle have the corrected
uniform powers. No scalar value beyond its upper endpoint is used. -/
theorem strip2B_A3PastScalarProduct {T U W V a q rho K C1 C2 M1 M2 d1 d2 : ℝ}
    (hV : V ∈ Icc (-W) 0) (hT : 0 < T) (hTU : T ≤ U) (hU1 : U ≤ 1) (hW : 0 < W)
    (ha : 0 < a) (ha1 : a ≤ 1) (hq : 0 ≤ q) (hrho : 0 < rho)
    (hK : 0 ≤ K) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2)
    (hbalance : rho*(q+1) = (a+2)/2) (hwidth : W ≤ K*T^rho)
    {f g au av : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-U) (-T) ×ˢ Icc (-W) V))
    (hg : ContinuousOn g (Icc (-U) (-T) ×ˢ Icc (-W) V))
    (hau : ContinuousOn au (Icc (-U) (-T) ×ˢ Icc (-W) V))
    (hav : ContinuousOn av (Icc (-U) (-T) ×ˢ Icc (-W) V))
    (hA : ∀ t ∈ Icc (-W) V, (∫ s in -U..-T, |s|^a*f (s,t)^2) ≤ M2*U^d2)
    (hD : (∫ s in -U..-T, ∫ t in -W..V, |s|^(-1 : ℝ)*g (s,t)^2) ≤ M1*U^d1)
    (hauB : ∀ z ∈ Icc (-U) (-T) ×ˢ Icc (-W) V, |au z| ≤ C1*|z.1|^(-1 : ℝ))
    (havB : ∀ z ∈ Icc (-U) (-T) ×ˢ Icc (-W) V,
      |av z| ≤ C2*|z.1|^(-(1/2 : ℝ))*(T^(a+3/2)+|z.2|^q)) :
    (∫ s in -U..-T, ∫ t in -W..V, |(f (s,t)+au (s,t))*(g (s,t)+av (s,t))|) ≤
      Real.sqrt (K*M1*M2)*U^((d1+d2+rho+1-a)/2) +
      Real.sqrt ((2*C2^2)*M2/a*(K^2+K^(2*q+2)))*U^(d2/2+1) +
      Real.sqrt (C1^2*(2*K/rho)*M1)*U^(d1/2+rho/4) +
      2*C1*C2*(K+K^(q+1))*U^((a+1)/2) := by
  have hab : -U ≤ -T := neg_le_neg hTU
  have hcd : -W ≤ V := hV.1
  let R := Icc (-U) (-T) ×ˢ Icc (-W) V
  let F := fun z => |(f z+au z)*(g z+av z)|
  let P := fun z => |f z| *|g z|
  let Q := fun z => |f z| *|av z|
  let L := fun z => |au z| *|g z|
  let N := fun z => |au z| *|av z|
  have hF : ContinuousOn F R := ((hf.add hau).mul (hg.add hav)).abs
  have hP : ContinuousOn P R := hf.abs.mul hg.abs
  have hQ : ContinuousOn Q R := hf.abs.mul hav.abs
  have hL : ContinuousOn L R := hau.abs.mul hg.abs
  have hN : ContinuousOn N R := hau.abs.mul hav.abs
  have hsum := ((hP.add hQ).add hL).add hN
  have hmono := intervalIntegral.integral_mono_on (μ := volume) hab
    ((strip2B_outerIntervalIntegrable hab hcd hF).1)
    ((strip2B_outerIntervalIntegrable hab hcd hsum).1) (fun s hs => by
      have hmap : ∀ t ∈ Icc (-W) V, (s,t) ∈ R := fun t ht => ⟨hs,ht⟩
      apply intervalIntegral.integral_mono_on hcd
        ((hF.comp (continuous_const.prodMk continuous_id).continuousOn hmap).intervalIntegrable_of_Icc hcd)
        ((hsum.comp (continuous_const.prodMk continuous_id).continuousOn hmap).intervalIntegrable_of_Icc hcd)
      intro t _
      change |(f (s,t)+au (s,t))*(g (s,t)+av (s,t))| ≤
        |f (s,t)| *|g (s,t)| + |f (s,t)| *|av (s,t)| +
        |au (s,t)| *|g (s,t)| + |au (s,t)| *|av (s,t)|
      calc
        _ ≤ (|f (s,t)|+|au (s,t)|)*(|g (s,t)|+|av (s,t)|) := by
          rw [abs_mul]
          exact mul_le_mul (abs_add_le _ _) (abs_add_le _ _) (abs_nonneg _) (by positivity)
        _ = _ := by ring)
  have hsplit : (∫ s in -U..-T, ∫ t in -W..V, (P+Q+L+N) (s,t)) =
      (∫ s in -U..-T, ∫ t in -W..V, P (s,t)) +
      (∫ s in -U..-T, ∫ t in -W..V, Q (s,t)) +
      (∫ s in -U..-T, ∫ t in -W..V, L (s,t)) +
      (∫ s in -U..-T, ∫ t in -W..V, N (s,t)) := by
    have hadd {A B : ℝ × ℝ → ℝ} (hA : ContinuousOn A R) (hB : ContinuousOn B R) :
        (∫ s in -U..-T, ∫ t in -W..V, (A+B) (s,t)) =
          (∫ s in -U..-T, ∫ t in -W..V, A (s,t)) +
          (∫ s in -U..-T, ∫ t in -W..V, B (s,t)) := by
      have hi (s : ℝ) (hs : s ∈ Icc (-U) (-T)) :
          (∫ t in -W..V, (A+B) (s,t)) =
            (∫ t in -W..V, A (s,t)) + (∫ t in -W..V, B (s,t)) := by
        have hmap : ∀ t ∈ Icc (-W) V, (s,t) ∈ R := fun t ht => ⟨hs,ht⟩
        exact intervalIntegral.integral_add
          ((hA.comp (continuous_const.prodMk continuous_id).continuousOn hmap).intervalIntegrable_of_Icc hcd)
          ((hB.comp (continuous_const.prodMk continuous_id).continuousOn hmap).intervalIntegrable_of_Icc hcd)
      calc
        _ = ∫ s in -U..-T, ((∫ t in -W..V, A (s,t)) + (∫ t in -W..V, B (s,t))) := by
          apply intervalIntegral.integral_congr
          intro s hs
          rw [uIcc_of_le hab] at hs
          exact hi s hs
        _ = _ := intervalIntegral.integral_add
          ((strip2B_outerIntervalIntegrable hab hcd hA).1)
          ((strip2B_outerIntervalIntegrable hab hcd hB).1)
    rw [hadd ((hP.add hQ).add hL) hN,hadd (hP.add hQ) hL,hadd hP hQ]
  change (∫ s in -U..-T, ∫ t in -W..V, F (s,t)) ≤
    (∫ s in -U..-T, ∫ t in -W..V, (P+Q+L+N) (s,t)) at hmono
  rw [hsplit] at hmono
  have hp := strip2B_errorPastProductUniform hT hTU hV ha1 hrho.le hK hM1 hM2
    hwidth hf hg hA hD
  have hqB := strip2B_A3OutgoingPastScalarMixed (q := 2*q) hV hT hTU hU1 hW ha
    (by linarith : 0 ≤ 2*q) hrho.le hK (show 0 ≤ 2*C2^2 by positivity) hM2
    (by nlinarith only [hbalance]) hwidth hf hav hA (fun z hz =>
      strip2B_A3OutgoingSquareOfBound hT
        (abs_pos.mpr (hz.1.2.trans_lt (neg_neg_of_pos hT)).ne)
        (abs_nonneg z.2) hC2 (havB z hz))
  have hl := strip2B_A3IncomingPastScalarMixed hV hT hTU hU1 hW.le hrho hK hM1 hC1
    hwidth hau hg hauB hD
  have hn := strip2B_A3ApproximatePastProduct hV hT hTU hU1 hW ha.le hq hrho.le
    hK hC1 hC2 hbalance hwidth hau hav hauB havB
  exact hmono.trans (add_le_add (add_le_add (add_le_add hp hqB) hl) hn)

end CriticalCollapse.RrChainC
