module

public import CriticalCollapse.Proofs.Rij276.LapseWeights

@[expose] public section
namespace CriticalCollapse.Prio7

/-- Graph node R63B-4 K2a (RR-63B-STEPS §5.2 and arXiv v1 L.1203).
The curve lower bound absorbs the dominant integrated lapse term
into the scalar exponent's half-power kernel, with the exact
Region I similarity exponent. -/
theorem r63b4_incomingLapseWeight {U V K d : ℝ}
    (hU : 0 < U) (hV : 0 < V) (_hVU : V ≤ U)
    (hK : 0 < K) (hd : 1/2 ≤ d) (hCurve : K*U^(d+2) ≤ V) :
    let δ := (1-d)*(3+2*d)/2
    U*(U/V)^d ≤ K^(-(d-1/2))*U^δ*Real.sqrt (U/V) := by
  intro δ
  let X := U/V
  let b := d-1/2
  have hX : 0 < X := div_pos hU hV
  have hb : 0 ≤ b := sub_nonneg.mpr hd
  have hU' : 0 < U^(d+2) := Real.rpow_pos_of_pos hU _
  have hXC : X ≤ K⁻¹*U^(-(d+1)) := by
    calc
      _ ≤ U/(K*U^(d+2)) := div_le_div_of_nonneg_left hU.le (mul_pos hK hU') hCurve
      _ = _ := by
        have hprod : U^(-(d+1))*U^(d+2) = U := by
          rw [← Real.rpow_add hU,show -(d+1)+(d+2) = 1 by ring,Real.rpow_one]
        apply (div_eq_iff (mul_ne_zero hK.ne' hU'.ne')).2
        calc
          U = U^(-(d+1))*U^(d+2) := hprod.symm
          _ = (K⁻¹*U^(-(d+1)))*(K*U^(d+2)) := by field_simp
  have hPower := Real.rpow_le_rpow hX.le hXC hb
  have hPowEq : (K⁻¹*U^(-(d+1)))^b = K^(-b)*U^(-(d+1)*b) := by
    rw [Real.mul_rpow (inv_nonneg.mpr hK.le) (Real.rpow_nonneg hU.le _),
      Real.inv_rpow hK.le,← Real.rpow_neg hK.le,Real.rpow_mul hU.le]
  rw [hPowEq] at hPower
  calc
    U*X^d = (U*X^b)*Real.sqrt X := by
      rw [Real.sqrt_eq_rpow,mul_assoc,← Real.rpow_add hX]
      congr 2
      dsimp [b]
      ring
    _ ≤ (U*(K^(-b)*U^(-(d+1)*b)))*Real.sqrt X :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPower hU.le) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [← mul_assoc U,mul_comm U, mul_assoc (K^(-b))]
      congr 1
      congr 1
      nth_rw 1 [← Real.rpow_one U]
      rw [← Real.rpow_add hU]
      congr 1
      dsimp [b,δ]
      ring

end CriticalCollapse.Prio7
