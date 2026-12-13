module

public import CriticalCollapse.Proofs.Ria279.ClippedGeometrySeven

@[expose] public section
namespace CriticalCollapse.Ria279
open Set MeasureTheory CentreExt Ri211

/-- Graph node R63B-3-SRC-CLIPPED (RR-63B-STEPS L157):
the incoming squared power kernel on the truncated segment is bounded
by the full source kernel. Only the nonnegative kernel is extended. -/
theorem r63b3srcClipped_incomingKernel7 {u v seam t d R : ℝ}
    (huv : u ≤ v) (hv : v < 0) (hseam : u ≤ seam) (ht : t ∈ Icc u v)
    (hd : 3/4 ≤ d) (hR : 0 ≤ R) (hgap : v-u ≤ 4*R) :
    (∫ s in u..min t seam, (|s|^(d-1/2)*|t|^(-d-1/2))^2) ≤
      (2*Real.sqrt R*|u|^(d-1/2)*|t|^(-d-1/2))^2 := by
  have ht0 : t < 0 := ht.2.trans_lt hv
  have hc : ContinuousOn (fun s : ℝ => (|s|^(d-1/2)*|t|^(-d-1/2))^2) (Icc u t) := by
    apply ContinuousOn.pow
    exact (continuous_abs.continuousOn.rpow_const
      (fun s hs => Or.inl (abs_pos.mpr (hs.2.trans_lt ht0).ne).ne')).mul continuousOn_const
  have hm := r63b3srcClipped_majorant_extension7 ht.1 hseam
    (hc.intervalIntegrable_of_Icc (μ := volume) ht.1) (fun _ _ => sq_nonneg _)
  exact hm.trans (improveA1_incoming_kernel huv hv ht hd hR hgap)

/-- Graph node R63B-3-SRC-CLIPPED (RR-63B-STEPS L157):
Cauchy–Schwarz uses exactly the incoming flux on [u,min(t,u_eps)]
contained in Delta. No scalar field or scalar flux is extended outside
Delta; only its explicit nonnegative squared power kernel is enlarged. -/
theorem r63b3srcClipped_incomingSchwarz7 {u v seam t d R F : ℝ}
    (huv : u ≤ v) (hv : v < 0) (hseam : u ≤ seam) (ht : t ∈ Icc u v)
    (hd : 3/4 ≤ d) (hR : 0 ≤ R) (hF : 0 ≤ F) (hgap : v-u ≤ 4*R)
    {a : ℝ × ℝ → ℝ} (ha : ContinuousOn a (clippedDelta7 u v seam))
    (hflux : (∫ s in u..min t seam, (a (s,t))^2) ≤ F) :
    (∫ s in u..min t seam, |s|^(d-1/2)*|t|^(-d-1/2)*|a (s,t)|) ≤
      (2*Real.sqrt R*|u|^(d-1/2)*|t|^(-d-1/2))*Real.sqrt F := by
  have ht0 : t < 0 := ht.2.trans_lt hv
  have hcut : u ≤ min t seam := le_min ht.1 hseam
  have hw : ContinuousOn (fun s : ℝ => |s|^(d-1/2)*|t|^(-d-1/2)) (Icc u (min t seam)) := by
    exact (continuous_abs.continuousOn.rpow_const (fun s hs => Or.inl
      (abs_pos.mpr ((hs.2.trans (min_le_left _ _)).trans_lt ht0).ne).ne')).mul continuousOn_const
  have ha' : ContinuousOn (fun s => a (s,t)) (Icc u (min t seam)) :=
    ha.comp (by fun_prop) (fun s hs => r63b3srcClipped_incoming7 ht hs)
  have hh := riaEs_slice_schwarz hcut hF
    (show 0 ≤ 2*Real.sqrt R*|u|^(d-1/2)*|t|^(-d-1/2) by positivity)
    hw ha' (r63b3srcClipped_incomingKernel7 huv hv hseam ht hd hR hgap) hflux
  simpa only [abs_mul,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)] using hh

/-- Graph node R63B-3-SRC-CLIPPED (RR-63B-STEPS L157):
outgoing Cauchy–Schwarz is performed on the full outgoing segment of
a point of Delta; that entire segment is still inside Delta. -/
theorem r63b3srcClipped_outgoingSchwarz7 {u v seam s t F k : ℝ}
    (hp : (s,t) ∈ clippedDelta7 u v seam) (hF : 0 ≤ F) (hk : 0 ≤ k)
    {a w : ℝ × ℝ → ℝ}
    (ha : ContinuousOn a (clippedDelta7 u v seam))
    (hw : ContinuousOn w (clippedDelta7 u v seam))
    (hkernel : (∫ z in s..v, (w (s,z))^2) ≤ k^2)
    (hflux : (∫ z in s..v, (a (s,z))^2) ≤ F) :
    (∫ z in s..v, |w (s,z)| * |a (s,z)|) ≤ k*Real.sqrt F := by
  have hsv : s ≤ v := (le_min_iff.mp hp.2.1).1.trans hp.2.2
  exact riaEs_slice_schwarz hsv hF hk
    (hw.comp (by fun_prop) (fun z hz => r63b3srcClipped_outgoing7 hp hz))
    (ha.comp (by fun_prop) (fun z hz => r63b3srcClipped_outgoing7 hp hz)) hkernel hflux

end CriticalCollapse.Ria279
