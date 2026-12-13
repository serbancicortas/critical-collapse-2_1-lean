module

public import CriticalCollapse.Proofs.RrChainB.ChartInverse
public import CriticalCollapse.Proofs.Paste1D.Paste1D

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull

/-- Graph node RR-F1-CH-DEF (RR-F1-DOWNSTREAM §3.4(b), H-Gamma):
the source constant extension is C1 across the seam when the right
first jet is zero. Only one-sided source regularity is used. -/
theorem rrF1ChDef_constantExtension_C1 {H : ℝ → ℝ} {a s b : ℝ}
    (has : a ≤ s) (hsb : s ≤ b) (hH : ContDiffOn ℝ 1 H (Icc s b))
    (hzero : derivWithin H (Icc s b) s = 0) :
    ContDiffOn ℝ 1 (fun v => if s < v then H v else H s) (Icc a b) := by
  let E := fun v => if s < v then H v else H s
  have hL : EqOn E (fun _ => H s) (Icc a s) := by
    intro v hv
    simp only [E,ite_eq_right (not_lt.mpr hv.2)]
  have hR : EqOn E H (Icc s b) := by
    intro v hv
    dsimp only [E]
    by_cases hlt : s < v
    · simp only [ite_eq_left hlt]
    · have he : v = s := le_antisymm (not_lt.mp hlt) hv.1
      simp only [he,lt_self_iff_false,ite_false]
  apply Paste1D.bpChi_paste1D 1 (contDiffOn_const.congr hL) (hH.congr hR)
  intro j hj
  have hj' : j = 0 ∨ j = 1 := by omega
  rcases hj' with rfl | rfl
  · rfl
  · simp only [iteratedDerivWithin_one]
    rw [derivWithin_congr hL (hL ⟨has,le_rfl⟩),
      derivWithin_congr hR (hR ⟨le_rfl,hsb⟩),hzero]
    simp only [derivWithin_fun_const,Pi.zero_apply]

/-- Graph node RR-F1-CH-DEF (RR-F1-DOWNSTREAM §3.4(a),(b)):
the actual constant-extended anomaly produces a C2 chart and inverse
across the seam; its ordinary seam Jacobian equals exp(H(s)). -/
theorem rrF1ChDef_seamChart {H : ℝ → ℝ} {a s b : ℝ}
    (has : a < s) (hsb : s < b) (hH : ContDiffOn ℝ 1 H (Icc s b))
    (hzero : derivWithin H (Icc s b) s = 0) :
    let E := fun v => if s < v then H v else H s
    ContDiffOn ℝ 1 E (Icc a b) ∧
    IsIncrDiffeoOn 2 (renormalizedV E b)
      (Function.invFunOn (renormalizedV E b) (Icc a b))
      (Icc a b) (Icc (renormalizedV E b a) b) ∧
    HasDerivAt (renormalizedV E b) (Real.exp (H s)) s := by
  intro E
  have hE := rrF1ChDef_constantExtension_C1 has.le hsb.le hH hzero
  refine ⟨hE,rrF1ChDef_diffeomorphism (has.trans hsb) 1 hE,?_⟩
  have hd := (rrF1ChDef_hasDerivWithinAt hE.continuousOn
    (show s ∈ Icc a b from ⟨has.le,hsb.le⟩)).hasDerivAt (Icc_mem_nhds has hsb)
  simpa only [E,lt_self_iff_false,ite_false] using hd

end CriticalCollapse.RrChainB
