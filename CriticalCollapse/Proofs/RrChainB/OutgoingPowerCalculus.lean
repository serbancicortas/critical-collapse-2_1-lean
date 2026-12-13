module

public import CriticalCollapse.Proofs.RrChainB.ChartSeam
public import CriticalCollapse.Proofs.RrChainC.FirstStripObjects

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set RrChainC

/-- RR-F1-DOWNSTREAM section 3: the inverse negative outgoing power
coordinate v(V)=-|V|^(2m), on V<0. Here m is real. -/
noncomputable def outgoingPowerInverse (m V : ℝ) : ℝ := -(-V)^(2*m)

/-- Graph node RR-F1-CH-DEF (RR-F1-DOWNSTREAM section 3.1): both
actual derivatives of the inverse real power coordinate on its negative
domain, with no integral restriction on m. -/
theorem rrF1ChDef_powerInverseJets {m V : ℝ} (hV : V < 0) :
    HasDerivAt (outgoingPowerInverse m) (2*m*(-V)^(2*m-1)) V ∧
    HasDerivAt (fun W : ℝ => 2*m*(-W)^(2*m-1))
      (-(2*m)*(2*m-1)*(-V)^(2*m-2)) V := by
  have hne : -V ≠ 0 := (neg_pos.mpr hV).ne'
  constructor
  · have H := (((hasDerivAt_id V).neg.rpow_const (p := 2*m) (Or.inl hne)).neg)
    change HasDerivAt (fun W : ℝ => -(-W)^(2*m))
      (-((-1)*(2*m)*(-V)^(2*m-1))) V at H
    change HasDerivAt (fun W : ℝ => -(-W)^(2*m)) _ V
    convert H using 1
    ring
  · have H := (((hasDerivAt_id V).neg.rpow_const (p := 2*m-1) (Or.inl hne)).const_mul (2*m))
    change HasDerivAt (fun W : ℝ => 2*m*(-W)^(2*m-1))
      ((2*m)*((-1)*(2*m-1)*(-V)^(2*m-1-1))) V at H
    convert H using 1
    ring_nf

/-- Graph node RR-F1-CH-DEF (RR-F1-DOWNSTREAM sections 3.1 and
3.4): the actual inverse power coordinate is smooth and strictly
increasing throughout the negative axis. -/
theorem rrF1ChDef_powerInverseGeometry {m : ℝ} (hm : 0 < m) :
    ContDiffOn ℝ 3 (outgoingPowerInverse m) (Iio (0 : ℝ)) ∧
    StrictMonoOn (outgoingPowerInverse m) (Iio (0 : ℝ)) := by
  constructor
  · apply ContDiffOn.neg
    apply ContDiffOn.rpow_const_of_ne (by fun_prop)
    intro V (hV : V < 0)
    exact (neg_pos.mpr hV).ne'
  · intro V (hV : V < 0) W (hW : W < 0) hVW
    apply neg_lt_neg
    apply Real.rpow_lt_rpow (by linarith only [hW]) (by linarith only [hVW])
    positivity

/-- Graph node RR-F1-CH-DEF (RR-F1-DOWNSTREAM section 3.1):
the real power coordinate and its constructed inverse cancel on v<0. -/
theorem rrF1ChDef_powerInverse_left {m v : ℝ} (hm : 0 < m) (hv : v < 0) :
    outgoingPowerInverse m (-|v|^(1/(2*m))) = v := by
  unfold outgoingPowerInverse
  rw [neg_neg,← Real.rpow_mul (abs_nonneg _),
    one_div_mul_cancel (show 2*m ≠ 0 by positivity),Real.rpow_one,abs_of_neg hv,neg_neg]

end CriticalCollapse.RrChainB
