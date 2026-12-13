module

public import CriticalCollapse.Proofs.RrChainC.StripTransversalBounds

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set MeasureTheory

/-- Graph node STRIP2-B (STRIP2-CLOSE §§2.6–2.7): the strip
width absorbs the terminal power in a product of the two energy
square roots. The coefficient is fixed before T,U,W and remains
uniform even when the terminal exponent s is negative. -/
theorem strip2B_mixedWidthPowers {T U W K M1 M2 d1 d2 rho s : ℝ}
    (hT : 0 < T) (hTU : T ≤ U) (hW : 0 ≤ W) (hK : 0 ≤ K)
    (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2) (hexp : 0 ≤ rho+s)
    (hwidth : W ≤ K*T^rho) :
    Real.sqrt (W*(M2*U^d2))*Real.sqrt (T^s*(M1*U^d1)) ≤
      Real.sqrt (K*M1*M2)*U^((d1+d2+rho+s)/2) := by
  have hU : 0 < U := hT.trans_le hTU
  have hws : W*T^s ≤ K*U^(rho+s) := by
    calc
      _ ≤ (K*T^rho)*T^s :=
        mul_le_mul_of_nonneg_right hwidth (Real.rpow_nonneg hT.le s)
      _ = K*T^(rho+s) := by rw [mul_assoc,← Real.rpow_add hT]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hT.le hTU hexp) hK
  have hprod : (W*(M2*U^d2))*(T^s*(M1*U^d1)) ≤
      (K*M1*M2)*U^(d1+d2+rho+s) := by
    calc
      _ = (W*T^s)*((M1*M2)*(U^d1*U^d2)) := by ring
      _ ≤ (K*U^(rho+s))*((M1*M2)*(U^d1*U^d2)) :=
        mul_le_mul_of_nonneg_right hws (by positivity)
      _ = (K*M1*M2)*((U^d1*U^d2)*U^(rho+s)) := by ring
      _ = _ := by rw [← Real.rpow_add hU,← Real.rpow_add hU]; congr 2; ring
  rw [← Real.sqrt_mul (show 0 ≤ W*(M2*U^d2) by positivity)]
  refine (Real.sqrt_le_sqrt hprod).trans_eq ?_
  have hroot : Real.sqrt (U^(d1+d2+rho+s)) = U^((d1+d2+rho+s)/2) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hU.le]
    congr 1
    ring
  rw [Real.sqrt_mul (show 0 ≤ K*M1*M2 by positivity),hroot]

/-- Graph node STRIP2-B (STRIP2-CLOSE §2.6, first term): the
complete A2 mixed energy integral has its corrected epsilon-uniform
power after the source width relation absorbs T^(a-1). -/
theorem strip2B_A2MixedUniform {T U W a rho K M1 M2 d1 d2 : ℝ}
    (hT : 0 < T) (hTU : T ≤ U) (hW : 0 < W) (ha : a ≤ 1)
    (hK : 0 ≤ K) (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2)
    (hexp : 0 ≤ rho+a-1) (hwidth : W ≤ K*T^rho)
    {f g : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-U) (-T) ×ˢ Icc (-W) 0))
    (hg : ContinuousOn g (Icc (-U) (-T) ×ˢ Icc (-W) 0))
    (hA : ∀ t ∈ Icc (-W) 0,
      (∫ s in -U..-T, |s|^a*f (s,t)^2) ≤ M2*U^d2)
    (hD : (∫ s in -U..-T, ∫ t in -W..0, |s|^(-1 : ℝ)*g (s,t)^2) ≤ M1*U^d1) :
    (∫ s in -U..-T, ∫ t in -W..0, |s|^(a-1)*|f (s,t)| * |g (s,t)|) ≤
      Real.sqrt (K*M1*M2)*U^((d1+d2+rho+a-1)/2) := by
  have hh := strip2B_A2MixedTerm (neg_le_neg hTU) (neg_neg_of_pos hT)
    (neg_nonpos.mpr hW.le) ha hf hg hA hD
  simp only [zero_sub,neg_neg,abs_neg,abs_of_pos hT] at hh
  have hb := strip2B_mixedWidthPowers (s := a-1) (d1 := d1) (d2 := d2)
    hT hTU hW.le hK hM1 hM2 (by linarith only [hexp]) hwidth
  have he : (d1+d2+rho+(a-1))/2 = (d1+d2+rho+a-1)/2 := by ring
  rw [he] at hb
  exact hh.trans hb

/-- Graph node STRIP2-B (STRIP2-CLOSE §2.7(e3)): the full
error-error A3 integral has the corrected epsilon-uniform exponent,
with one coefficient preceding all three cone scales. -/
theorem strip2B_errorProductUniform {T U W a rho K M1 M2 d1 d2 : ℝ}
    (hT : 0 < T) (hTU : T ≤ U) (hW : 0 < W) (ha : a ≤ 1) (hrho : 0 ≤ rho)
    (hK : 0 ≤ K) (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2) (hwidth : W ≤ K*T^rho)
    {f g : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-U) (-T) ×ˢ Icc (-W) 0))
    (hg : ContinuousOn g (Icc (-U) (-T) ×ˢ Icc (-W) 0))
    (hA : ∀ t ∈ Icc (-W) 0,
      (∫ s in -U..-T, |s|^a*f (s,t)^2) ≤ M2*U^d2)
    (hD : (∫ s in -U..-T, ∫ t in -W..0, |s|^(-1 : ℝ)*g (s,t)^2) ≤ M1*U^d1) :
    (∫ s in -U..-T, ∫ t in -W..0, |f (s,t)| * |g (s,t)|) ≤
      Real.sqrt (K*M1*M2)*U^((d1+d2+rho+1-a)/2) := by
  have hU : 0 < U := hT.trans_le hTU
  have hh := strip2B_errorProduct (neg_le_neg hTU) (neg_neg_of_pos hT)
    (neg_nonpos.mpr hW.le) ha hf hg hA hD
  simp only [zero_sub,neg_neg,abs_neg,abs_of_pos hU] at hh
  have hwidthU : W ≤ K*U^rho := hwidth.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hT.le hTU hrho) hK)
  have hb := strip2B_mixedWidthPowers (T := U) (s := 1-a) (d1 := d1) (d2 := d2)
    hU le_rfl hW.le hK hM1 hM2 (by linarith only [hrho,ha]) hwidthU
  have he : (d1+d2+rho+(1-a))/2 = (d1+d2+rho+1-a)/2 := by ring
  rw [he] at hb
  exact hh.trans hb

end CriticalCollapse.RrChainC
