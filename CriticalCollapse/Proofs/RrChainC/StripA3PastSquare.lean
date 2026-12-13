module

public import CriticalCollapse.Proofs.RrChainC.StripA3PastMajorants

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set MeasureTheory

/-- Graph node STRIP2-B (STRIP2-CLOSE §2.7(e1)): integrate the
outgoing approximate square on the available rectangle, extending
only its explicit nonnegative power majorant to zero. -/
theorem strip2B_A3OutgoingPastSquareIntegral {T U W V a q C : ℝ}
    (hV : V ∈ Icc (-W) 0) (hT : 0 < T) (hTU : T ≤ U) (hW : 0 < W) (ha : 0 < a)
    (hq : 0 ≤ q) (hC : 0 ≤ C) {g : ℝ × ℝ → ℝ}
    (hg : ContinuousOn g (Icc (-U) (-T) ×ˢ Icc (-W) V))
    (hgb : ∀ z ∈ Icc (-U) (-T) ×ˢ Icc (-W) V,
      g z^2 ≤ C*|z.1|^(-1 : ℝ)*(T^(2*a+3)+|z.2|^q)) :
    (∫ s in -U..-T, ∫ t in -W..V, |s|^(-a)*g (s,t)^2) ≤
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
  have hsub : Icc (-U) (-T) ×ˢ Icc (-W) V ⊆ R :=
    prod_mono Subset.rfl (Icc_subset_Icc_right hV.2)
  have hleft := ((hc (-a)).mono hsub).mul (hg.pow 2)
  have hright : ContinuousOn (fun z : ℝ × ℝ =>
      C*|z.1|^(-a-1)*(T^(2*a+3)+|z.2|^q)) R :=
    ((hc (-a-1)).const_mul C).mul hQ
  have hi := strip2B_pastRectangleMajorant hab hV hleft hright
    (fun p _ => by positivity) (fun p hp => by
      rcases p with ⟨s,t⟩
      obtain ⟨hs,ht⟩ := hp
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


end CriticalCollapse.RrChainC
