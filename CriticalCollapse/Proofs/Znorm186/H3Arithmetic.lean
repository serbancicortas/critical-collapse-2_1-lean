module

public import CriticalCollapse.Proofs.ReadyD179.Consts

@[expose] public section
namespace CriticalCollapse.Znorm186

/-- Graph node C3X-H3: real arithmetic combining
the source top sup and Z₃ bounds into the displayed T₃ estimate.
This is the closing numerical step, not an additional hypothesis of a root theorem. -/
theorem c3xH3_total_arithmetic {δ β L l κ₃ C_A η₃ T Z Tp Zp : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hβ : 0 ≤ β) (hβ1 : β < 1) (hl : 1 ≤ l) (_hL : 0 ≤ L) (hLl : L ≤ l)
    (hT : 0 ≤ T) (hZ : 0 ≤ Z)
    (hTp : Tp ≤ κ₃+570*L^5+15*L*δ*T)
    (hZp : Zp ≤ C_A*η₃+δ^(1-β)*(1100*l^6+1100*l^5*T+3100*l^5*Z)) :
    Tp+Zp ≤ (κ₃+C_A*η₃+570*L^5+1100*l^6)+4300*l^5*δ^(1-β)*(T+Z) := by
  have hpow : δ ≤ δ^(1-β) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (show 1-β ≤ 1 by linarith)
  have hl0 : 0 ≤ l := by linarith
  have hl5 : l ≤ l^5 := by
    calc l = l*1 := by ring
      _ ≤ l*l^4 := mul_le_mul_of_nonneg_left (one_le_pow₀ hl) hl0
      _ = l^5 := by ring
  have hL5 : L ≤ l^5 := hLl.trans hl5
  have hterm : 15*L*δ*T ≤ 15*l^5*δ^(1-β)*T := by gcongr
  have hd : 0 ≤ δ^(1-β) := Real.rpow_nonneg hδ.le _
  have hd1 : δ^(1-β) ≤ 1 := Real.rpow_le_one hδ.le hδ1 (by linarith)
  have hc0 := mul_le_mul_of_nonneg_right hd1 (by positivity : 0 ≤ 1100*l^6)
  nlinarith [mul_nonneg (mul_nonneg (pow_nonneg hl0 5) hd) hT,
    mul_nonneg (mul_nonneg (pow_nonneg hl0 5) hd) hZ]

end CriticalCollapse.Znorm186
