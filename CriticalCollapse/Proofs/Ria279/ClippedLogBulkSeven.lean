module

public import CriticalCollapse.Proofs.Ria279.ClippedWeightedSeven

@[expose] public section
namespace CriticalCollapse.Ria279
open Set MeasureTheory CentreExt Ri211

/-- R63B-3-SRC-CLIPPED, RR-63B-STEPS L157: the outgoing logarithmic
bulk majorant uses fluxes only on the outgoing segments contained in Delta.
The explicit nonnegative outer constant is extended to [u,v]. -/
theorem r63b3srcClipped_logBulk7 {u v seam F : ℝ} (huv : u ≤ v) (hv : v < 0)
    (hseam : u ≤ seam) (hF : 0 ≤ F) {b : ℝ × ℝ → ℝ}
    (hb : ContinuousOn b (clippedDelta7 u v seam))
    (hflux : ∀ s ∈ Icc u (min v seam), (∫ t in s..v, (b (s,t))^2) ≤ F) :
    (∫ s in u..min v seam, ∫ t in s..v, Real.sqrt (|s|/|t|)*|b (s,t)|) ≤
      Real.sqrt F*((v-u)*Real.sqrt (|u| *Real.log (|u|/|v|))) := by
  have hu := huv.trans_lt hv
  have hU : 0 < |u| := abs_pos.mpr hu.ne
  have hV : 0 < |v| := abs_pos.mpr hv.ne
  have hVU : |v| ≤ |u| := by rw [abs_of_neg hu,abs_of_neg hv]; linarith only [huv]
  have hlog : 0 ≤ Real.log (|u|/|v|) := Real.log_nonneg ((one_le_div hV).2 hVU)
  let w := fun p : ℝ × ℝ => Real.sqrt (|p.1|/|p.2|)
  have hw : ContinuousOn w (centreTriangle u v) :=
    (continuous_fst.abs.continuousOn.div continuous_snd.abs.continuousOn
      (fun p hp => (abs_pos.mpr (hp.2.2.trans_lt hv).ne).ne')).sqrt
  have hkernel : ∀ s ∈ Icc u v, (∫ t in s..v, (w (s,t))^2) ≤
      (Real.sqrt (|u| *Real.log (|u|/|v|)))^2 := by
    intro s hs
    have hs0 : s < 0 := hs.2.trans_lt hv
    have hsn : 0 < |s| := abs_pos.mpr hs0.ne
    have he : (∫ t in s..v, (w (s,t))^2) = |s| *Real.log (|s|/|v|) := by
      calc
        _ = ∫ t in s..v, |s| *(|t|)⁻¹ := by
          apply intervalIntegral.integral_congr
          intro t ht
          dsimp only [w]
          rw [Real.sq_sqrt (div_nonneg (abs_nonneg _) (abs_nonneg _)),div_eq_mul_inv]
        _ = _ := by rw [intervalIntegral.integral_const_mul,integral_abs_inv hs.2 hv]
    rw [he,Real.sq_sqrt (mul_nonneg hU.le hlog)]
    have hsu : |s| ≤ |u| := by rw [abs_of_neg hs0,abs_of_neg hu]; linarith only [hs.1]
    have hsv : |v| ≤ |s| := by rw [abs_of_neg hs0,abs_of_neg hv]; linarith only [hs.2]
    exact mul_le_mul hsu
      (Real.log_le_log (div_pos hsn hV) (div_le_div_of_nonneg_right hsu hV.le))
      (Real.log_nonneg ((one_le_div hV).2 hsv)) hU.le
  have hh := r63b3srcClipped_outgoingWeighted7 huv hseam hF
    (hw.mono (fun _ hp => ⟨hp.1,(le_min_iff.mp hp.2.1).1,hp.2.2⟩)) hb continuousOn_const
    (fun _ _ => Real.sqrt_nonneg _) (fun s hs => hkernel s ⟨hs.1,hs.2.trans (min_le_left _ _)⟩) hflux
  simp only [w,abs_of_nonneg (Real.sqrt_nonneg _),intervalIntegral.integral_const,smul_eq_mul] at hh
  exact hh

end CriticalCollapse.Ria279
