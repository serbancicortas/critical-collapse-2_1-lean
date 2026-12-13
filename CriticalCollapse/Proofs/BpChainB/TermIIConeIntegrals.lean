module

public import CriticalCollapse.Proofs.BpChainB.TermIIConeProducts
public import CriticalCollapse.Proofs.BpChainB.LogarithmicWeights
public import CriticalCollapse.Proofs.BpChainB.IncomingMajorants

@[expose] public section
namespace CriticalCollapse.BpChainB
open Set MeasureTheory

/-- BP-PERT-b#terms,: integrate the
Piece A cone density against the exact incoming logarithm. -/
theorem termIIA_incoming_density {u0 u L A S m : ℝ} {w gamma x : ℝ → ℝ}
    (hu : u ∈ Ico u0 0) (hL : 0 < L) (hA : 0 ≤ A)
    (hwc : ContinuousOn w (Icc u0 u)) (hgc : ContinuousOn gamma (Icc u0 u))
    (hxc : ContinuousOn x (Icc u0 u))
    (hw : ∀ t ∈ Icc u0 u, 0 ≤ w t) (hg : ∀ t ∈ Icc u0 u, 0 ≤ gamma t)
    (hF1 : ∀ t ∈ Icc u0 u, w t*gamma t ≤ 2*A)
    (hF3 : ∀ t ∈ Icc u0 u, w t ≤ t^2/|u0|^2)
    (hF7 : ∀ t ∈ Icc u0 u, w t*(x t)^2 ≤ (512*A/L^2)*|t|⁻¹*S^2) :
    (∫ t in u0..u, 8*m^2*|t|⁻¹^4*gamma t*(w t)^4*(x t)^2) ≤
      8192*m^2*A^2/(L^2*|u0|^4)*S^2*Real.log (|u0|/|u|) := by
  have hU : 0 < |u0| := abs_pos.mpr (hu.1.trans_lt hu.2).ne
  have hr : ∀ t ∈ Icc u0 u, 0 < |t| :=
    fun t ht => abs_pos.mpr (ht.2.trans_lt hu.2).ne
  have hic : ContinuousOn (fun t : ℝ => |t|⁻¹) (Icc u0 u) :=
    continuousOn_id.abs.inv₀ (fun t ht => (hr t ht).ne')
  have hfc := (((hic.pow 4).const_mul (8*m^2)).mul hgc).mul (hwc.pow 4) |>.mul (hxc.pow 2)
  have hmc := hic.const_mul (8192*m^2*A^2/(L^2*|u0|^4)*S^2)
  have hi := intervalIntegral.integral_mono_on hu.1
    (hfc.intervalIntegrable_of_Icc (μ := volume) hu.1)
    (hmc.intervalIntegrable_of_Icc (μ := volume) hu.1) (fun t ht => ?_)
  · rw [intervalIntegral.integral_const_mul,incoming_reciprocal_integral hu] at hi
    exact hi
  · have hh := termIIA_cone_product (m := m) (hr t ht) hU hL hA (hw t ht) (hg t ht)
      (hF1 t ht) (by simpa only [sq_abs] using hF3 t ht) (hF7 t ht)
    convert hh using 1 <;> ring

/-- BP-PERT-b#terms,: the complete
Piece B cone-density integral, retaining its exact U-minus-two factor. -/
theorem termIIB_incoming_density {u0 u A Q N F : ℝ} {w gamma q : ℝ → ℝ}
    (hu : u ∈ Ico u0 0) (hA : 0 ≤ A) (hQ : 0 ≤ Q) (hF : 0 ≤ F)
    (hwc : ContinuousOn w (Icc u0 u)) (hgc : ContinuousOn gamma (Icc u0 u))
    (hw : ∀ t ∈ Icc u0 u, 0 ≤ w t) (hg : ∀ t ∈ Icc u0 u, 0 ≤ gamma t)
    (hq : ∀ t ∈ Icc u0 u, 0 ≤ q t ∧ q t ≤ Q)
    (hF1 : ∀ t ∈ Icc u0 u, w t*gamma t ≤ 2*A)
    (hF3 : ∀ t ∈ Icc u0 u, w t ≤ t^2/|u0|^2)
    (hP2 : ∀ t ∈ Icc u0 u, N ≤ (w t)^2*|t| *q t*gamma t) :
    (∫ t in u0..u, 320000*N*F*|t|⁻¹^4*gamma t*(w t)^2) ≤
      1280000*A^2/|u0|^2*F*Q := by
  have hU : 0 < |u0| := abs_pos.mpr (hu.1.trans_lt hu.2).ne
  have hr : ∀ t ∈ Icc u0 u, 0 < |t| :=
    fun t ht => abs_pos.mpr (ht.2.trans_lt hu.2).ne
  have hic : ContinuousOn (fun t : ℝ => |t|⁻¹) (Icc u0 u) :=
    continuousOn_id.abs.inv₀ (fun t ht => (hr t ht).ne')
  have hfc := (((hic.pow 4).const_mul (320000*N*F)).mul hgc).mul (hwc.pow 2)
  have hi := incoming_constant_majorant hu
    (show 0 ≤ 1280000*A^2/|u0|^4*F*|u0| *Q by positivity) hfc (fun t ht => ?_)
  · convert hi using 1
    field_simp
  · have hh := termIIB_cone_product (hr t ht) hU hA (hw t ht) (hg t ht)
      (hq t ht).1 (hq t ht).2 hF (hF1 t ht)
      (by simpa only [sq_abs] using hF3 t ht) (hP2 t ht)
    have htU : |t| ≤ |u0| := by
      rw [abs_of_neg (ht.2.trans_lt hu.2), abs_of_neg (hu.1.trans_lt hu.2)]
      linarith only [ht.1]
    exact hh.trans (by gcongr)

end CriticalCollapse.BpChainB
