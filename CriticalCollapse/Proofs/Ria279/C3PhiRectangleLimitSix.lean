module

public import CriticalCollapse.Proofs.Ria279.C3PhiBulkFive

@[expose] public section
namespace CriticalCollapse.Ria279
open Set MeasureTheory

/-- Graph node RIB-C3PHI, centre limit and bulk in 2.5.1–2.5.2
(RI-GAPS-B L306–321): the off-centre rectangle identity, continuity
of the weighted third jet, and the P-G2 majorant imply its full bound.
Only the integrable inverse-square-root singularity is used. -/
theorem ribC3phi_weightedThird_of_rectangle6 {g G r : ℝ → ℝ} {u v R C T : ℝ}
    (huv : u < v) (hR : 0 ≤ R) (hC : 0 ≤ C) (hT : 0 ≤ T)
    (hg : ContinuousOn g (Icc u v)) (hgv : g v = 0)
    (hG : ContinuousOn G (Ioo u v))
    (hr : ∀ s ∈ Ioo u v, (v-s)/4 ≤ r s) (hgap : v-u ≤ 4*R)
    (hbound : ∀ s ∈ Ioo u v, |G s| ≤ C/Real.sqrt (r s)*T)
    (he : ∀ b ∈ Ico u v, g b-g u = ∫ s in u..b, G s) :
    |g u| ≤ 8*C*Real.sqrt R*T := by
  have hb (b : ℝ) (hb : b ∈ Ico u v) : |g u-g b| ≤ 8*C*Real.sqrt R*T := by
    have hi := ribC3phi_bulk_subinterval5 huv.le le_rfl hb.1 hb.2.le hR hC hT hG hr hgap hbound
    rw [abs_sub_comm,he b hb]
    have hh := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := G) hb.1
    rw [Real.norm_eq_abs] at hh
    exact hh.trans hi.2
  have hcl : closure (Ico u v) = Icc u v := closure_Ico huv.ne
  have hc : ContinuousOn (fun b => |g u-g b|) (Icc u v) := (continuousOn_const.sub hg).abs
  have hh := le_on_closure hb (by simpa only [hcl] using hc)
    (by simpa only [hcl] using (continuousOn_const : ContinuousOn (fun _ : ℝ => 8*C*Real.sqrt R*T) (Icc u v)))
    (show v ∈ closure (Ico u v) by rw [hcl]; exact ⟨huv.le,le_rfl⟩)
  simpa only [hgv,sub_zero] using hh

end CriticalCollapse.Ria279
