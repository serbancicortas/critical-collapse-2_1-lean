module

public import CriticalCollapse.Proofs.RrChainC.StripA3OutgoingMixed
public import CriticalCollapse.Proofs.RrChainC.StripA3ApproximateProduct
public import CriticalCollapse.Proofs.RrChainC.StripMixedUniform

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set MeasureTheory

/-- Graph node STRIP2-B (STRIP2-CLOSE §2.2): the approximate
outgoing scalar bound implies its squared template with the exact
retained terminal power. No independent square bound is assumed. -/
theorem strip2B_A3OutgoingSquareOfBound {T S a q C x g : ℝ}
    (hT : 0 < T) (hS : 0 < S) (hx : 0 ≤ x) (hC : 0 ≤ C)
    (hb : |g| ≤ C*S^(-(1/2 : ℝ))*(T^(a+3/2)+x^q)) :
    g^2 ≤ (2*C^2)*S^(-1 : ℝ)*(T^(2*a+3)+x^(2*q)) := by
  have hsquare := (sq_le_sq₀ (abs_nonneg g) (by positivity)).mpr hb
  simp only [sq_abs,mul_pow] at hsquare
  have hsum : (T^(a+3/2)+x^q)^2 ≤ 2*((T^(a+3/2))^2+(x^q)^2) := by
    nlinarith [sq_nonneg (T^(a+3/2)-x^q)]
  have hSp : (S^(-(1/2 : ℝ)))^2 = S^(-1 : ℝ) := by
    rw [← Real.rpow_mul_natCast hS.le]
    congr 1
    norm_num
  have hTp : (T^(a+3/2))^2 = T^(2*a+3) := by
    rw [← Real.rpow_mul_natCast hT.le]
    congr 1
    push_cast
    ring
  have hxp : (x^q)^2 = x^(2*q) := by
    rw [← Real.rpow_mul_natCast hx]
    congr 1
    push_cast
    ring
  have hm := mul_le_mul_of_nonneg_left hsum
    (show 0 ≤ C^2*(S^(-(1/2 : ℝ)))^2 by positivity)
  rw [hSp] at hsquare
  rw [hSp,hTp,hxp] at hm
  exact hsquare.trans (by nlinarith only [hm])

/-- Graph node STRIP2-B (STRIP2-CLOSE §2.7(e1)–(e3)): all
four scalar rows in the A3 mixed-lapse integral are assembled on a
closed bootstrap rectangle, with the corrected positive powers.
The generic error fields carry the two energy bounds; the source
approximate fields carry their first-derivative bounds. This is an
analytic assembly lemma, not a full-node predecessor interface. -/
theorem strip2B_A3ScalarProduct {T U W a q rho K C1 C2 M1 M2 d1 d2 : ℝ}
    (hT : 0 < T) (hTU : T ≤ U) (hU1 : U ≤ 1) (hW : 0 < W)
    (ha : 0 < a) (ha1 : a ≤ 1) (hq : 0 ≤ q) (hrho : 0 < rho)
    (hK : 0 ≤ K) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2)
    (hbalance : rho*(q+1) = (a+2)/2) (hwidth : W ≤ K*T^rho)
    {f g au av : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-U) (-T) ×ˢ Icc (-W) 0))
    (hg : ContinuousOn g (Icc (-U) (-T) ×ˢ Icc (-W) 0))
    (hau : ContinuousOn au (Icc (-U) (-T) ×ˢ Icc (-W) 0))
    (hav : ContinuousOn av (Icc (-U) (-T) ×ˢ Icc (-W) 0))
    (hA : ∀ t ∈ Icc (-W) 0, (∫ s in -U..-T, |s|^a*f (s,t)^2) ≤ M2*U^d2)
    (hD : (∫ s in -U..-T, ∫ t in -W..0, |s|^(-1 : ℝ)*g (s,t)^2) ≤ M1*U^d1)
    (hauB : ∀ z ∈ Icc (-U) (-T) ×ˢ Icc (-W) 0, |au z| ≤ C1*|z.1|^(-1 : ℝ))
    (havB : ∀ z ∈ Icc (-U) (-T) ×ˢ Icc (-W) 0,
      |av z| ≤ C2*|z.1|^(-(1/2 : ℝ))*(T^(a+3/2)+|z.2|^q)) :
    (∫ s in -U..-T, ∫ t in -W..0, |(f (s,t)+au (s,t))*(g (s,t)+av (s,t))|) ≤
      Real.sqrt (K*M1*M2)*U^((d1+d2+rho+1-a)/2) +
      Real.sqrt ((2*C2^2)*M2/a*(K^2+K^(2*q+2)))*U^(d2/2+1) +
      Real.sqrt (C1^2*(2*K/rho)*M1)*U^(d1/2+rho/4) +
      2*C1*C2*(K+K^(q+1))*U^((a+1)/2) := by
  have hab : -U ≤ -T := neg_le_neg hTU
  have hcd : -W ≤ (0 : ℝ) := neg_nonpos.mpr hW.le
  let R := Icc (-U) (-T) ×ˢ Icc (-W) 0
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
      have hmap : ∀ t ∈ Icc (-W) 0, (s,t) ∈ R := fun t ht => ⟨hs,ht⟩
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
  have hsplit : (∫ s in -U..-T, ∫ t in -W..0, (P+Q+L+N) (s,t)) =
      (∫ s in -U..-T, ∫ t in -W..0, P (s,t)) +
      (∫ s in -U..-T, ∫ t in -W..0, Q (s,t)) +
      (∫ s in -U..-T, ∫ t in -W..0, L (s,t)) +
      (∫ s in -U..-T, ∫ t in -W..0, N (s,t)) := by
    have hadd {A B : ℝ × ℝ → ℝ} (hA : ContinuousOn A R) (hB : ContinuousOn B R) :
        (∫ s in -U..-T, ∫ t in -W..0, (A+B) (s,t)) =
          (∫ s in -U..-T, ∫ t in -W..0, A (s,t)) +
          (∫ s in -U..-T, ∫ t in -W..0, B (s,t)) := by
      have hi (s : ℝ) (hs : s ∈ Icc (-U) (-T)) :
          (∫ t in -W..0, (A+B) (s,t)) =
            (∫ t in -W..0, A (s,t)) + (∫ t in -W..0, B (s,t)) := by
        have hmap : ∀ t ∈ Icc (-W) 0, (s,t) ∈ R := fun t ht => ⟨hs,ht⟩
        exact intervalIntegral.integral_add
          ((hA.comp (continuous_const.prodMk continuous_id).continuousOn hmap).intervalIntegrable_of_Icc hcd)
          ((hB.comp (continuous_const.prodMk continuous_id).continuousOn hmap).intervalIntegrable_of_Icc hcd)
      calc
        _ = ∫ s in -U..-T, ((∫ t in -W..0, A (s,t)) + (∫ t in -W..0, B (s,t))) := by
          apply intervalIntegral.integral_congr
          intro s hs
          rw [uIcc_of_le hab] at hs
          exact hi s hs
        _ = _ := intervalIntegral.integral_add
          ((strip2B_outerIntervalIntegrable hab hcd hA).1)
          ((strip2B_outerIntervalIntegrable hab hcd hB).1)
    rw [hadd ((hP.add hQ).add hL) hN,hadd (hP.add hQ) hL,hadd hP hQ]
  change (∫ s in -U..-T, ∫ t in -W..0, F (s,t)) ≤
    (∫ s in -U..-T, ∫ t in -W..0, (P+Q+L+N) (s,t)) at hmono
  rw [hsplit] at hmono
  have hp := strip2B_errorProductUniform hT hTU hW ha1 hrho.le hK hM1 hM2
    hwidth hf hg hA hD
  have hqB := strip2B_A3OutgoingScalarMixed (q := 2*q) hT hTU hU1 hW ha
    (by linarith : 0 ≤ 2*q) hrho.le hK (show 0 ≤ 2*C2^2 by positivity) hM2
    (by nlinarith only [hbalance]) hwidth hf hav hA (fun z hz =>
      strip2B_A3OutgoingSquareOfBound hT
        (abs_pos.mpr (hz.1.2.trans_lt (neg_neg_of_pos hT)).ne)
        (abs_nonneg z.2) hC2 (havB z hz))
  have hl := strip2B_A3IncomingScalarMixed hT hTU hU1 hW.le hrho hK hM1 hC1
    hwidth hau hg hauB hD
  have hn := strip2B_A3ApproximateProduct hT hTU hU1 hW ha.le hq hrho.le
    hK hC1 hC2 hbalance hwidth hau hav hauB havB
  exact hmono.trans (add_le_add (add_le_add (add_le_add hp hqB) hl) hn)

end CriticalCollapse.RrChainC
