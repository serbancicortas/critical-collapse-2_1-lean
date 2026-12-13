module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.Remainder
open Set

/-- EXT-BOOT, EXTE-CLOSE §3.4, b2: integrate the outgoing
square-root factor with no amplification of the incoming boundary
value. Radius monotonicity is proved from its nonnegative derivative
on the closed interval. Positivity is required only on that interval. -/
theorem exterior_boot_outgoing_factor {W B C : ℝ} (hW : 0 < W)
    {R dR f df G : ℝ → ℝ}
    (hR : ∀ v ∈ Icc 0 W, HasDerivWithinAt R (dR v) (Icc 0 W) v)
    (hf : ∀ v ∈ Icc 0 W, HasDerivWithinAt f (df v) (Icc 0 W) v)
    (hpos : ∀ v ∈ Icc 0 W, 0 < R v)
    (hincr : ∀ v ∈ Icc 0 W, 0 ≤ dR v)
    (hODE : ∀ v ∈ Icc 0 W, 2*df v+(dR v/R v)*f v = G v)
    (hsource : ∀ v ∈ Icc 0 W, |G v| ≤ C) (hedge : |f 0| ≤ B) :
    ∀ v ∈ Icc 0 W, |f v| ≤ B+C*v/2 := by
  have hm : MonotoneOn R (Icc 0 W) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun v hv => (hR v hv).continuousWithinAt)
      (fun v hv => (hR v (interior_subset hv)).mono interior_subset)
      (fun v hv => hincr v (interior_subset hv))
  let g := fun v => Real.sqrt (R v)*f v
  let dg := fun v => Real.sqrt (R v)*G v/2
  have hd : ∀ v ∈ Icc 0 W, HasDerivWithinAt g (dg v) (Icc 0 W) v := by
    intro v hv
    have H := ((hR v hv).sqrt (hpos v hv).ne').mul (hf v hv)
    have heq : dR v/(2*Real.sqrt (R v))*f v+Real.sqrt (R v)*df v = dg v := by
      dsimp only [dg]
      have hs := (Real.sqrt_pos.mpr (hpos v hv)).ne'
      have HH := hODE v hv
      field_simp [(hpos v hv).ne'] at HH
      field_simp [hs]
      rw [Real.sq_sqrt (hpos v hv).le]
      linear_combination HH
    convert H using 1
    exact heq.symm
  intro v hv
  have hv0 : (0:ℝ) ∈ Icc 0 W := ⟨le_rfl,hW.le⟩
  have hder : ∀ z ∈ Icc 0 v, HasDerivWithinAt g (dg z) (Icc 0 v) z := by
    intro z hz
    exact (hd z ⟨hz.1,hz.2.trans hv.2⟩).mono (Icc_subset_Icc le_rfl hv.2)
  have hbound : ∀ z ∈ Ico 0 v, ‖dg z‖ ≤ Real.sqrt (R v)*C/2 := by
    intro z hz
    have hzW : z ∈ Icc 0 W := ⟨hz.1,hz.2.le.trans hv.2⟩
    have hroot : Real.sqrt (R z) ≤ Real.sqrt (R v) :=
      Real.sqrt_le_sqrt (hm hzW hv hz.2.le)
    dsimp only [dg]
    rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact div_le_div_of_nonneg_right
      (mul_le_mul hroot (hsource z hzW) (abs_nonneg _) (Real.sqrt_nonneg _)) (by norm_num)
  have H := norm_image_sub_le_of_norm_deriv_le_segment' hder hbound v ⟨hv.1,le_rfl⟩
  simp only [Real.norm_eq_abs,sub_zero] at H
  have hbase : |g 0| ≤ Real.sqrt (R v)*B := by
    dsimp only [g]
    rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul (Real.sqrt_le_sqrt (hm hv0 hv hv.1)) hedge
      (abs_nonneg _) (Real.sqrt_nonneg _)
  have ht := abs_add_le (g v-g 0) (g 0)
  rw [sub_add_cancel] at ht
  have HH : Real.sqrt (R v)*|f v| ≤ Real.sqrt (R v)*(B+C*v/2) := by
    simpa only [g,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)] using
      ht.trans ((add_le_add H hbase).trans_eq (by ring))
  exact (mul_le_mul_iff_right₀ (Real.sqrt_pos.mpr (hpos v hv))).mp HH

end CriticalCollapse.Remainder
