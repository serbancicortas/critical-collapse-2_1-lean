module

public import CriticalCollapse.Proofs.Rrx294.DifferenceAlgebra
public import CriticalCollapse.Proofs.Rrx294.CommonRadius

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set

/-- Graph node RR-65-6, analytic propagation step (arXiv v1 L.2791-2805;
 C5): integrate the two slopes from their respective
matching endpoints. The two outgoing coordinates may have different widths.
This intermediate lemma does not assert the open slope or endpoint estimates. -/
theorem rr656_pairedPropagation
    {fE fB dE dB : ℝ → ℝ} {wE vE w v U eps k eta CE CB C0 : ℝ}
    (hw : w ∈ Icc wE 0) (hv : v ∈ Icc vE 0)
    (hU : 0 < U) (heps : 0 ≤ eps)
    (hCE : 0 ≤ CE) (hCB : 0 ≤ CB) (hC0 : 0 ≤ C0)
    (hE : ∀ x ∈ Icc wE 0, HasDerivWithinAt fE (dE x) (Icc wE 0) x)
    (hB : ∀ x ∈ Icc vE 0, HasDerivWithinAt fB (dB x) (Icc vE 0) x)
    (hDE : ∀ x ∈ Icc wE 0, |dE x| ≤ CE * U ^ (-20 : ℝ))
    (hDB : ∀ x ∈ Icc vE 0, |dB x| ≤ CB * U ^ (-20 : ℝ))
    (hmatch : |fE wE - fB vE| ≤ C0 * eps * U ^ (-k - eta))
    (hthin : Real.sqrt (|wE| + |vE|) ≤ eps) :
    |fE w - fB v| ≤ (C0 + CE + CB) * eps *
      (U ^ (-k - eta) + Real.sqrt (|wE| + |vE|) * U ^ (-20 : ℝ)) := by
  have hwE : wE ∈ Icc wE 0 := ⟨le_rfl, hw.1.trans hw.2⟩
  have hvE : vE ∈ Icc vE 0 := ⟨le_rfl, hv.1.trans hv.2⟩
  have hincE : |fE w - fE wE| ≤ CE * U ^ (-20 : ℝ) * |wE| := by
    have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hE
      (fun x hx => by simpa only [Real.norm_eq_abs] using hDE x hx)
      (convex_Icc wE 0) hwE hw
    have hx : |w - wE| ≤ |wE| := by
      rw [abs_of_nonneg (sub_nonneg.mpr hw.1), abs_of_nonpos hwE.2]
      linarith [hw.2]
    have HH : |fE w - fE wE| ≤ CE * U ^ (-20 : ℝ) * |w - wE| := by
      simpa only [Real.norm_eq_abs] using H
    exact HH.trans (mul_le_mul_of_nonneg_left hx (by positivity))
  have hincB : |fB v - fB vE| ≤ CB * U ^ (-20 : ℝ) * |vE| := by
    have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hB
      (fun x hx => by simpa only [Real.norm_eq_abs] using hDB x hx)
      (convex_Icc vE 0) hvE hv
    have hx : |v - vE| ≤ |vE| := by
      rw [abs_of_nonneg (sub_nonneg.mpr hv.1), abs_of_nonpos hvE.2]
      linarith [hv.2]
    have HH : |fB v - fB vE| ≤ CB * U ^ (-20 : ℝ) * |v - vE| := by
      simpa only [Real.norm_eq_abs] using H
    exact HH.trans (mul_le_mul_of_nonneg_left hx (by positivity))
  have htri : |fE w - fB v| ≤
      |fE w - fE wE| + |fE wE - fB vE| + |fB v - fB vE| := by
    have H1 := abs_sub_le (fE w) (fE wE) (fB v)
    have H2 := abs_sub_le (fE wE) (fB vE) (fB v)
    rw [abs_sub_comm (fB vE) (fB v)] at H2
    linarith
  have hwidth :
      CE * U ^ (-20 : ℝ) * |wE| + CB * U ^ (-20 : ℝ) * |vE| ≤
        (CE + CB) * (|wE| + |vE|) * U ^ (-20 : ℝ) := by
    nlinarith [mul_nonneg (mul_nonneg hCE (Real.rpow_nonneg hU.le (-20 : ℝ)))
      (abs_nonneg vE), mul_nonneg (mul_nonneg hCB (Real.rpow_nonneg hU.le (-20 : ℝ)))
      (abs_nonneg wE)]
  have hrem := Rrx294.rr656_thinStripRemainder
    (add_nonneg (abs_nonneg wE) (abs_nonneg vE)) hthin (add_nonneg hCE hCB) hU
  have hbase : C0 * eps * U ^ (-k - eta) ≤
      (C0 + CE + CB) * eps * U ^ (-k - eta) := by gcongr; linarith
  have hrest : (CE + CB) * eps * Real.sqrt (|wE| + |vE|) * U ^ (-20 : ℝ) ≤
      (C0 + CE + CB) * eps * Real.sqrt (|wE| + |vE|) * U ^ (-20 : ℝ) := by
    gcongr
    linarith
  nlinarith

end CriticalCollapse.RrChainD
