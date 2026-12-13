module

public import CriticalCollapse.Proofs.RiiEps.RetainedWeights

@[expose] public section

namespace CriticalCollapse.RiiEps

/-- Graph node RIIE1-D2SHARP (review C-AQ, restoration of the losses):
the strip-width coefficient and both incoming and outgoing power losses
are kept in the small-outgoing retained envelope. -/
theorem retained_width_with_loss {n U W C inLoss outLoss : ℝ}
    (hn : 4 ≤ n) (hU : 0 < U) (hU1 : U ≤ 1) (hW : 0 < W)
    (hC : 0 < C) (hout : outLoss ≤ n-3) :
    let a := 1-1/(2*n)
    let beta := (a+2)/(2*n)
    W ≤ C*U^beta →
    inLoss+beta*outLoss ≤ 23/64 →
    W^(n-2-outLoss)*U^(-2*a-9/2-inLoss) ≤
      C^(n-3-outLoss)*W*U^(-(25/4 : ℝ)) := by
  intro a beta hwidth hloss
  have hn0 : 0 < n := by linarith
  let p := n-3-outLoss
  have hp : 0 ≤ p := by dsimp [p]; linarith
  have hidentity : beta*(n-3)-2*a-9/2 = -(5+15/(4*n)-3/(4*n^2)) := by
    dsimp [beta,a]
    field_simp
    ring
  have hpw : W^(n-2-outLoss) = W*W^p := by
    rw [show n-2-outLoss = 1+p by dsimp [p]; ring, Real.rpow_add hW, Real.rpow_one]
  have hWpow : W^p ≤ C^p*U^(beta*p) := by
    calc
      _ ≤ (C*U^beta)^p := Real.rpow_le_rpow hW.le hwidth hp
      _ = _ := by rw [Real.mul_rpow hC.le (Real.rpow_nonneg hU.le _), ← Real.rpow_mul hU.le]
  have hcost : -(25/4 : ℝ) ≤ beta*p+(-2*a-9/2-inLoss) := by
    dsimp only [p]
    rw [mul_sub]
    linarith only [hidentity, hloss, saturated_exponent hn]
  calc
    _ = W*W^p*U^(-2*a-9/2-inLoss) := by rw [hpw]
    _ ≤ W*(C^p*U^(beta*p))*U^(-2*a-9/2-inLoss) := by gcongr
    _ = C^p*W*U^(beta*p+(-2*a-9/2-inLoss)) := by
      rw [Real.rpow_add hU]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hU hU1 hcost) (by positivity)

/-- Graph node RIIE1-D2SHARP (review C-AQ, curve-endpoint loss):
the matching-curve comparison converts a power of the lower incoming
endpoint to the corresponding outgoing power with its coefficient. -/
theorem retained_curve_endpoint_loss {s W beta C loss : ℝ}
    (hs : 0 < s) (hW : 0 < W) (hbeta : 0 < beta) (hC : 0 < C)
    (hloss : 0 ≤ loss) (hcurve : W ≤ C*s^beta) :
    s^(-loss) ≤ C^(loss/beta)*W^(-loss/beta) := by
  have hw : W/C ≤ s^beta := (div_le_iff₀ hC).mpr (by simpa [mul_comm] using hcurve)
  have hp : -loss/beta ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hloss) hbeta.le
  have hh := Real.rpow_le_rpow_of_nonpos (div_pos hW hC) hw hp
  rw [← Real.rpow_mul hs.le, show beta*(-loss/beta) = -loss by field_simp,
    Real.div_rpow hW.le hC.le, div_eq_mul_inv, ← Real.rpow_neg hC.le,
    show -(-loss/beta) = loss/beta by ring, mul_comm (W^(-loss/beta))] at hh
  exact hh

/-- Graph node RIIE1-D2SHARP (review C-AQ, nonsaturated middle rows):
the observation loss fits inside the 23/56 margin above the retained
large-outgoing exponent. -/
theorem retained_nonsaturated_with_loss {n U W loss : ℝ}
    (hn : 4 ≤ n) (hU : 0 < U) (hU1 : U ≤ 1) (hW : 0 < W)
    (hwidth : U^((3-1/(2*n))/(2*n-1)) ≤ W)
    (hloss : loss ≤ 23/56) :
    U^(1-1/(2*n)+3/2-loss)*W^(-5*n+1) ≤ W*U^(-(25/4 : ℝ)) := by
  have h := retained_nonsaturated_bound hn hU hU1 hW hwidth
  calc
    _ = (U^(1-1/(2*n)+3/2)*W^(-5*n+1))*U^(-loss) := by
      rw [sub_eq_add_neg (1-1/(2*n)+3/2) loss, Real.rpow_add hU]
      ring
    _ ≤ (W*U^(-(327/56 : ℝ)))*U^(-loss) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = W*U^(-(327/56 : ℝ)-loss) := by rw [mul_assoc, ← Real.rpow_add hU, sub_eq_add_neg]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hU hU1 (by linarith)) hW.le

end CriticalCollapse.RiiEps
