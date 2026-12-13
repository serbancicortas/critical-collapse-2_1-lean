module

public import CriticalCollapse.Proofs.Gt18p.PastIntegration
public import CriticalCollapse.Proofs.Gt18p.LogOperator

@[expose] public section

namespace CriticalCollapse
namespace Gt18p

open Set MeasureTheory

/--: the incoming Volterra integral on a null slice. -/
noncomputable def incomingIntegral (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∫ x in 0..p.1, f (x, p.2)

/-- Graph node GT-18p#delta-geometry-log-estimates:
the incoming primitive of a continuous source is continuous on the closed triangle. -/
theorem continuousOn_incomingIntegral {d : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (CentreExt.centreTriangle 0 d)) :
    ContinuousOn (incomingIntegral f) (CentreExt.centreTriangle 0 d) := by
  let D := CentreExt.centreTriangle 0 d
  let F : C(D, ℝ) := ⟨fun p => f p, hf.domRestrict⟩
  obtain ⟨G, hG⟩ := F.exists_restrict_eq (isCompact_centreTriangle d).isClosed
  have hGe : ∀ p ∈ D, G p = f p := by
    intro p hp
    exact congrArg (fun H : C(D, ℝ) => H ⟨p, hp⟩) hG
  have hGc : Continuous (fun p : ℝ × ℝ => ∫ x in 0..p.1, G (x, p.2)) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun p : ℝ × ℝ => fun x : ℝ => G (x, p.2))
    · fun_prop
    · exact continuous_fst
  apply hGc.continuousOn.congr
  intro p hp
  change (∫ x in 0..p.1, f (x, p.2)) = ∫ x in 0..p.1, G (x, p.2)
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hp.1] at hx
  exact (hGe (x, p.2) ⟨hx.1, hx.2.trans hp.2.1, hp.2.2⟩).symm

/-- Graph node GT-18p#delta-geometry-log-estimates:
continuity of the incoming integral over the truncated triangle `Δ_s`. -/
theorem continuousOn_past_slice {s d : ℝ} (hs : 0 ≤ s) {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (CentreExt.centreTriangle 0 d)) :
    ContinuousOn (fun v => ∫ u in 0..min s v, f (u, v)) (Icc 0 d) := by
  let D := CentreExt.centreTriangle 0 d
  have hm : MapsTo (fun v => (min s v, v)) (Icc 0 d) D := by
    intro v hv
    exact ⟨le_min hs hv.1, min_le_right _ _, hv.2⟩
  exact (continuousOn_incomingIntegral hf).comp
    ((continuous_const.min continuous_id).prodMk continuous_id).continuousOn hm

/-- Graph node GT-18p#delta-geometry-log-estimates:
the full two-dimensional log-kernel `L²` estimate on `Δ_s`.
The factor is the outer triangle width; no scalar flux is used. -/
theorem volterra_gap_L2_triangle {s d : ℝ} (hs : 0 ≤ s) (hsd : s ≤ d) (hd : 0 < d)
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (CentreExt.centreTriangle 0 d)) :
    (∫ u in 0..s, ∫ v in u..d, incomingIntegral f (u, v) ^ 2) ≤
      d * (∫ u in 0..s, ∫ v in u..d, (v - u) * f (u, v) ^ 2) := by
  have hTc : ContinuousOn (fun p => incomingIntegral f p ^ 2) (CentreExt.centreTriangle 0 d) :=
    (continuousOn_incomingIntegral hf).pow 2
  have hEc : ContinuousOn (fun p => (p.2 - p.1) * f p ^ 2) (CentreExt.centreTriangle 0 d) :=
    (continuous_snd.sub continuous_fst).continuousOn.mul (hf.pow 2)
  rw [past_integral_swap hs hsd hTc, past_integral_swap hs hsd hEc]
  have hTouter := (continuousOn_past_slice hs hTc).intervalIntegrable_of_Icc (μ := volume) hd.le
  have hEouter := (continuousOn_past_slice hs hEc).intervalIntegrable_of_Icc (μ := volume) hd.le
  have hi : (∫ v in 0..d, ∫ u in 0..min s v, incomingIntegral f (u, v) ^ 2) ≤
      ∫ v in 0..d, d * (∫ u in 0..min s v, (v - u) * f (u, v) ^ 2) := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo hd.le hTouter (hEouter.const_mul d)
    intro v hv
    have ha : 0 ≤ min s v := le_min hs hv.1.le
    have hm : MapsTo (fun x => (x, v)) (Icc 0 (min s v)) (CentreExt.centreTriangle 0 d) := by
      intro x hx
      exact ⟨hx.1, hx.2.trans (min_le_right _ _), hv.2.le⟩
    have hfc := hf.comp (continuous_id.prodMk continuous_const).continuousOn hm
    have hvol := volterra_gap_L2 ha (min_le_right s v) hv.1 hfc
    have henergy : 0 ≤ ∫ u in 0..min s v, (v - u) * f (u, v) ^ 2 := by
      apply intervalIntegral.integral_nonneg ha
      intro u hu
      exact mul_nonneg (sub_nonneg.mpr (hu.2.trans (min_le_right _ _))) (sq_nonneg _)
    exact hvol.trans (mul_le_mul_of_nonneg_right hv.2.le henergy)
  simpa only [intervalIntegral.integral_const_mul] using hi

end Gt18p
end CriticalCollapse
