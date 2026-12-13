module

public import CriticalCollapse.Proofs.Ria279.C2ForcingVRoot
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section
namespace CriticalCollapse.Ria279
open Set Filter Topology DoubleNull

/-- Graph node RIB-F2, centre differentiation of E5 (RI-GAPS-B L219–253):
a radius-weighted first-derivative bound passes to the endpoint derivative
by taking slopes on a nondegenerate closed interval. -/
theorem ribF2_endpoint_slope {f r w : ℝ → ℝ} {A h df dr : ℝ}
    (hh : 0 < h) (hf : HasDerivWithinAt f df (Icc 0 h) 0)
    (hr : HasDerivWithinAt r dr (Icc 0 h) 0)
    (hw : ContinuousWithinAt w (Icc 0 h) 0)
    (hf0 : f 0 = 0) (hr0 : r 0 = 0)
    (hb : ∀ s ∈ Icc 0 h, |f s| ≤ A*r s*w s) :
    |df| ≤ A*dr*w 0 := by
  let F := 𝓝[Icc 0 h \ {0}] (0:ℝ)
  have : F.NeBot := by
    dsimp only [F]
    rw [← accPt_principal_iff_nhdsWithin,← uniqueDiffWithinAt_iff_accPt]
    exact uniqueDiffOn_Icc hh 0 ⟨le_rfl,hh.le⟩
  have hfs : Tendsto (fun s => |f s/s|) F (𝓝 |df|) := by
    simpa only [slope_def_field,hf0,sub_zero] using (hasDerivWithinAt_iff_tendsto_slope.mp hf).abs
  have hrs : Tendsto (fun s => r s/s) F (𝓝 dr) := by
    have he : slope r 0 = (fun s => r s/s) := by
      funext s
      simp only [slope_def_field,hr0,sub_zero]
    have hh := hasDerivWithinAt_iff_tendsto_slope.mp hr
    rw [he] at hh
    exact hh
  have hws : Tendsto w F (𝓝 (w 0)) := hw.tendsto.mono_left (nhdsWithin_mono _ sdiff_subset)
  apply le_of_tendsto_of_tendsto hfs ((tendsto_const_nhds.mul hrs).mul hws)
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : s ∈ Icc 0 h \ {(0:ℝ)} := hs
  have hs0 : 0 < s := lt_of_le_of_ne hs'.1.1 (Ne.symm hs'.2)
  rw [abs_div,abs_of_pos hs0]
  have hm := div_le_div_of_nonneg_right (hb s hs'.1) hs0.le
  convert hm using 1; ring

/-- Graph node RIB-F2, actual within-domain endpoint derivative
(RI-GAPS-B L219–253): E5 controls the second forcing derivative on
Gamma without requiring a C2 forcing extension as a hypothesis. -/
theorem ribF2_centre_derivative {D : Set (ℝ × ℝ)} {g r w : ℝ × ℝ → ℝ}
    {t h A : ℝ} (hh : 0 < h) (hA : 0 ≤ A) (hw0 : 0 ≤ w (t,t))
    (htube : ∀ s ∈ Icc 0 h, (t,t+s) ∈ D)
    (hr : DifferentiableWithinAt ℝ r D (t,t))
    (hw : ContinuousWithinAt w D (t,t))
    (hr0 : r (t,t) = 0) (hgv : g (t,t) = 0) (hrv : partialV D r (t,t) = 1/2)
    (hb : ∀ p ∈ D, |g p| ≤ A*r p*w p) :
    |partialV D g (t,t)| ≤ (A/2)*w (t,t) := by
  by_cases hd : DifferentiableWithinAt ℝ g D (t,t)
  · have hl : HasDerivWithinAt (fun s : ℝ => (t,t+s)) ((0:ℝ),1) (Icc 0 h) 0 :=
      by simpa only [Pi.add_apply,id_eq,zero_add] using
        (hasDerivWithinAt_const 0 (Icc 0 h) t).prodMk
          ((hasDerivWithinAt_const 0 (Icc 0 h) t).add (hasDerivWithinAt_id 0 (Icc 0 h)))
    have hdg : HasFDerivWithinAt g (fderivWithin ℝ g D (t,t)) D (t,t+0) := by
      simpa only [add_zero] using hd.hasFDerivWithinAt
    have hdf := hdg.comp_hasDerivWithinAt 0 hl htube
    have hdr0 : HasFDerivWithinAt r (fderivWithin ℝ r D (t,t)) D (t,t+0) := by
      simpa only [add_zero] using hr.hasFDerivWithinAt
    have hdr := hdr0.comp_hasDerivWithinAt 0 hl htube
    change HasDerivWithinAt (fun s => g (t,t+s)) (partialV D g (t,t)) (Icc 0 h) 0 at hdf
    change HasDerivWithinAt (fun s => r (t,t+s)) (partialV D r (t,t)) (Icc 0 h) 0 at hdr
    rw [hrv] at hdr
    have hw' : ContinuousWithinAt (fun s => w (t,t+s)) (Icc 0 h) 0 := by
      have hw0' : ContinuousWithinAt w D (t,t+0) := by simpa only [add_zero] using hw
      have hc := hw0'.comp (f := fun s : ℝ => (t,t+s)) (x := 0) hl.continuousWithinAt htube
      simpa only [Function.comp_def] using hc
    have hh' := ribF2_endpoint_slope hh hdf hdr hw'
      (by simpa only [add_zero] using hgv) (by simpa only [add_zero] using hr0)
      (fun s hs => hb (t,t+s) (htube s hs))
    convert hh' using 1; ring
  · change |fderivWithin ℝ g D (t,t) (0,1)| ≤ _
    rw [fderivWithin_zero_of_not_differentiableWithinAt hd]
    simp only [zero_apply,abs_zero]
    exact mul_nonneg (div_nonneg hA (by norm_num)) hw0

end CriticalCollapse.Ria279
