module

public import CriticalCollapse.Proofs.RrChainC.StripA3PastMajorants

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set MeasureTheory

/-- Graph node STRIP2-B (STRIP2-CLOSE §2.7(e)): the local
approximate product has the same explicit bound as its full-strip
majorant, without unknown fields above its current upper endpoint. -/
theorem strip2B_A3ApproximatePastProductIntegral {T U W V a q C1 C2 : ℝ}
    (hV : V ∈ Icc (-W) 0) (hT : 0 < T) (hTU : T ≤ U) (hW : 0 < W) (hq : 0 ≤ q)
    (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) {f g : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-U) (-T) ×ˢ Icc (-W) V))
    (hg : ContinuousOn g (Icc (-U) (-T) ×ˢ Icc (-W) V))
    (hfb : ∀ z ∈ Icc (-U) (-T) ×ˢ Icc (-W) V, |f z| ≤ C1*|z.1|^(-1 : ℝ))
    (hgb : ∀ z ∈ Icc (-U) (-T) ×ˢ Icc (-W) V,
      |g z| ≤ C2*|z.1|^(-(1/2 : ℝ))*(T^(a+3/2)+|z.2|^q)) :
    (∫ s in -U..-T, ∫ t in -W..V, |f (s,t)| *|g (s,t)|) ≤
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
  have hi := strip2B_pastRectangleMajorant hab hV hleft hright
    (fun p _ => by positivity) (fun p hp => by
      rcases p with ⟨s,t⟩
      obtain ⟨hs,ht⟩ := hp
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


end CriticalCollapse.RrChainC
