module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.RrChainC

/-- Graph node STRIP2-DT (source L.1124–1141, L.1167–1173,
L.1204,L.1242): both Region I scalar-error monomials are absorbed by
the required outgoing data weights at every derivative order. This
uses the actual Region I curve inequality, including its coefficient. -/
theorem strip2Dt_overlapScalarPowers {T W K a m delta : ℝ}
    (hT : 0 < T) (hT1 : T ≤ 1) (hW : 0 < W) (hW1 : W ≤ 1)
    (hK : 0 < K) (ha : 0 ≤ a) (hm : 0 ≤ m) (hdelta : 0 ≤ delta)
    (hcurve : K*T^(a+2) ≤ W^(2*m)) (k : ℝ) :
    T^(a+1)*W^(1-k) ≤ K^(-(1 : ℝ)/2)*W^(m-k)*T^(-(1 : ℝ)/2) ∧
    T^delta*W^(2*m-k) ≤ W^(m-k)*T^(-(1 : ℝ)/2) := by
  have hroot : T^((a+2)/2) ≤ K^(-(1 : ℝ)/2)*W^m := by
    have H := Real.rpow_le_rpow (by positivity : 0 ≤ K*T^(a+2)) hcurve
      (by norm_num : (0 : ℝ) ≤ 1/2)
    rw [Real.mul_rpow hK.le (by positivity),← Real.rpow_mul hT.le,
      ← Real.rpow_mul hW.le] at H
    have e1 : (a+2)*((1 : ℝ)/2) = (a+2)/2 := by ring
    have e2 : (2*m)*((1 : ℝ)/2) = m := by ring
    rw [e1,e2] at H
    have H' := mul_le_mul_of_nonneg_left H (Real.rpow_nonneg hK.le (-(1 : ℝ)/2))
    have einv : K^(-(1 : ℝ)/2)*K^((1 : ℝ)/2) = 1 := by
      rw [← Real.rpow_add hK]; norm_num
    simpa only [← mul_assoc,einv,one_mul] using H'
  have hTpow : T^(a+3/2 : ℝ) ≤ T^((a+2)/2) :=
    Real.rpow_le_rpow_of_exponent_ge hT hT1 (by linarith only [ha])
  have hmain : T^(a+3/2 : ℝ) ≤ K^(-(1 : ℝ)/2)*W^m := hTpow.trans hroot
  have hmW : W^(m+(1-k)) ≤ W^(m-k) :=
    Real.rpow_le_rpow_of_exponent_ge hW hW1 (by linarith)
  constructor
  · calc
      _ = (T^(a+3/2 : ℝ)*W^(1-k))*T^(-(1 : ℝ)/2) := by
        rw [mul_right_comm,← Real.rpow_add hT]
        congr 1
        ring
      _ ≤ ((K^(-(1 : ℝ)/2)*W^m)*W^(1-k))*T^(-(1 : ℝ)/2) := by gcongr
      _ = K^(-(1 : ℝ)/2)*W^(m+(1-k))*T^(-(1 : ℝ)/2) := by
        rw [Real.rpow_add hW]; ring
      _ ≤ _ := by gcongr
  · have hpT : T^delta ≤ T^(-(1 : ℝ)/2) :=
      Real.rpow_le_rpow_of_exponent_ge hT hT1 (by linarith only [hdelta])
    have hpW : W^(2*m-k) ≤ W^(m-k) :=
      Real.rpow_le_rpow_of_exponent_ge hW hW1 (by linarith only [hm])
    calc
      _ ≤ T^(-(1 : ℝ)/2)*W^(m-k) := mul_le_mul hpT hpW (by positivity) (by positivity)
      _ = _ := by ring

end CriticalCollapse.RrChainC
