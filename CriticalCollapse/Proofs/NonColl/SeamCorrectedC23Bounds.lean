module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace CriticalCollapse.NonColl

open Set

/-- Graph node SEAM-C3-S1 (RR-64-B-C23 §3.1). Bound a real power on a positive interval. -/
private theorem boxPowerBound {x lo hi e E : ℝ} (hlo : 0 < lo) (hx : x ∈ Icc lo hi)
    (hE : 0 ≤ E) (he : -E ≤ e ∧ e ≤ E) :
    x^e ≤ max (hi^E) (lo^(-E)) := by
  rcases le_total 1 x with hx₁ | hx₁
  · exact ((Real.rpow_le_rpow_of_exponent_le hx₁ he.2).trans
      (Real.rpow_le_rpow (hlo.le.trans hx.1) hx.2 hE)).trans (le_max_left _ _)
  · exact ((Real.rpow_le_rpow_of_exponent_ge (hlo.trans_le hx.1) hx₁ he.1).trans
      (Real.rpow_le_rpow_of_nonpos hlo hx.1 (neg_nonpos.mpr hE))).trans (le_max_right _ _)

/-- Graph node SEAM-C3-S1 (RR-64-B-C23 §1.3, RR64B-CLOSE §2.4).
On a fixed positive box for the corrected-chart scales `U, W, Uc`,
one bound dominates all eleven C23 right-hand sides, including both
scalar rows in (C2-φ). The exponents are real and the bound applies
on both open sides of the seam. -/
theorem seamC3S1_correctedC23WeightsOnCompactBox (a m : ℝ)
    {uLo uHi wLo wHi cLo cHi : ℝ}
    (huLo : 0 < uLo) (hwLo : 0 < wLo) (hcLo : 0 < cLo) :
    ∃ B ≥ 0, ∀ U W Uc : ℝ, U ∈ Icc uLo uHi → W ∈ Icc wLo wHi → Uc ∈ Icc cLo cHi →
      U^(2*a+3) + U^(a+2)*W^(m-1)*Uc^(-(1/2):ℝ) + W^(2*m-2) ≤ B ∧
      W^(m-2) + U^(2*a+5/2) ≤ B ∧
      U^(-(3/2):ℝ)*W^(m-2) + U^(2*a+1) ≤ B ∧
      U^a + W^(m-1)*U^(-(3/2):ℝ) ≤ B ∧
      U^a ≤ B ∧
      U^(2*a+2) + U^(a+1)*W^(m-1)*Uc^(-(1/2):ℝ) ≤ B ∧
      U^(2*a+1) + U^(-(3/2):ℝ)*W^(m-2) ≤ B ∧
      U^(2*a+2) + W^(m-2)*Uc^(-(1/2):ℝ) ≤ B ∧
      U^(3*a+4) + U^(a+2)*W^(m-2)*Uc^(-(1/2):ℝ) + W^(2*m-3) ≤ B ∧
      U^(3*a+7/2) + W^(m-3) + W^(m-2)*Uc^(-(1/2):ℝ)*U^(a+3/2) ≤ B ∧
      U^(3*a+3) + W^(m-2)*Uc^(-(1/2):ℝ) + W^(m-3)*U^(-(1/2):ℝ) ≤ B ∧
      U^(4*a+5) + U^(a+2)*W^(m-2)*Uc^(-(1/2):ℝ) + W^(m-3) ≤ B := by
  let E := 8*(|a|+|m|+1)
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  let bu := max (uHi^E) (uLo^(-E))
  let bw := max (wHi^E) (wLo^(-E))
  let bc := max (cHi^E) (cLo^(-E))
  have hbu : 0 ≤ bu := (Real.rpow_nonneg huLo.le _).trans (le_max_right _ _)
  have hbw : 0 ≤ bw := (Real.rpow_nonneg hwLo.le _).trans (le_max_right _ _)
  have hbc : 0 ≤ bc := (Real.rpow_nonneg hcLo.le _).trans (le_max_right _ _)
  let B := bu*bw*bc
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg hbu hbw) hbc
  refine ⟨3*B,by positivity,?_⟩
  intro U W Uc hU hW hUc
  have hMon (i j k : ℝ) (h : (-E ≤ i ∧ i ≤ E) ∧ (-E ≤ j ∧ j ≤ E) ∧ (-E ≤ k ∧ k ≤ E)) : U^i*W^j*Uc^k ≤ B :=
    mul_le_mul (mul_le_mul (boxPowerBound huLo hU hE h.1) (boxPowerBound hwLo hW hE h.2.1)
      (Real.rpow_nonneg (hwLo.le.trans hW.1) _) hbu)
      (boxPowerBound hcLo hUc hE h.2.2) (Real.rpow_nonneg (hcLo.le.trans hUc.1) _)
      (mul_nonneg hbu hbw)
  have ha₁ := le_abs_self a
  have ha₂ := neg_le_abs a
  have hm₁ := le_abs_self m
  have hm₂ := neg_le_abs m
  have ha₀ := abs_nonneg a
  have hm₀ := abs_nonneg m
  have h01 := hMon (2*a+3) 0 0 (by
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> dsimp only [E] <;>
      linarith only [ha₀,ha₁,ha₂,hm₀,hm₁,hm₂])
  have h02 := hMon (a+2) (m-1) (-(1/2)) (by
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> dsimp only [E] <;>
      linarith only [ha₀,ha₁,ha₂,hm₀,hm₁,hm₂])
  have h03 := hMon 0 (2*m-2) 0 (by
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> dsimp only [E] <;>
      linarith only [ha₀,ha₁,ha₂,hm₀,hm₁,hm₂])
  have h04 := hMon 0 (m-2) 0 (by
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> dsimp only [E] <;>
      linarith only [ha₀,ha₁,ha₂,hm₀,hm₁,hm₂])
  have h05 := hMon (2*a+5/2) 0 0 (by
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> dsimp only [E] <;>
      linarith only [ha₀,ha₁,ha₂,hm₀,hm₁,hm₂])
  have h06 := hMon (-(3/2)) (m-2) 0 (by
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> dsimp only [E] <;>
      linarith only [ha₀,ha₁,ha₂,hm₀,hm₁,hm₂])
  have h07 := hMon (2*a+1) 0 0 (by
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> dsimp only [E] <;>
      linarith only [ha₀,ha₁,ha₂,hm₀,hm₁,hm₂])
  have h08 := hMon a 0 0 (by
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> dsimp only [E] <;>
      linarith only [ha₀,ha₁,ha₂,hm₀,hm₁,hm₂])
  have h09 := hMon (-(3/2)) (m-1) 0 (by
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> dsimp only [E] <;>
      linarith only [ha₀,ha₁,ha₂,hm₀,hm₁,hm₂])
  have h10 := hMon (2*a+2) 0 0 (by
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> dsimp only [E] <;>
      linarith only [ha₀,ha₁,ha₂,hm₀,hm₁,hm₂])
  have h11 := hMon (a+1) (m-1) (-(1/2)) (by
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> dsimp only [E] <;>
      linarith only [ha₀,ha₁,ha₂,hm₀,hm₁,hm₂])
  have h12 := hMon 0 (m-2) (-(1/2)) (by
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> dsimp only [E] <;>
      linarith only [ha₀,ha₁,ha₂,hm₀,hm₁,hm₂])
  have h13 := hMon (3*a+4) 0 0 (by
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> dsimp only [E] <;>
      linarith only [ha₀,ha₁,ha₂,hm₀,hm₁,hm₂])
  have h14 := hMon (a+2) (m-2) (-(1/2)) (by
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> dsimp only [E] <;>
      linarith only [ha₀,ha₁,ha₂,hm₀,hm₁,hm₂])
  have h15 := hMon 0 (2*m-3) 0 (by
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> dsimp only [E] <;>
      linarith only [ha₀,ha₁,ha₂,hm₀,hm₁,hm₂])
  have h16 := hMon (3*a+7/2) 0 0 (by
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> dsimp only [E] <;>
      linarith only [ha₀,ha₁,ha₂,hm₀,hm₁,hm₂])
  have h17 := hMon 0 (m-3) 0 (by
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> dsimp only [E] <;>
      linarith only [ha₀,ha₁,ha₂,hm₀,hm₁,hm₂])
  have h18 := hMon (a+3/2) (m-2) (-(1/2)) (by
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> dsimp only [E] <;>
      linarith only [ha₀,ha₁,ha₂,hm₀,hm₁,hm₂])
  have h19 := hMon (3*a+3) 0 0 (by
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> dsimp only [E] <;>
      linarith only [ha₀,ha₁,ha₂,hm₀,hm₁,hm₂])
  have h20 := hMon (-(1/2)) (m-3) 0 (by
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> dsimp only [E] <;>
      linarith only [ha₀,ha₁,ha₂,hm₀,hm₁,hm₂])
  have h21 := hMon (4*a+5) 0 0 (by
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> dsimp only [E] <;>
      linarith only [ha₀,ha₁,ha₂,hm₀,hm₁,hm₂])
  simp only [Real.rpow_zero,mul_one,one_mul] at h01 h03 h04 h05 h06 h07 h08 h09 h10 h12 h13 h15 h16 h17 h19 h20 h21
  rw [mul_comm] at h09 h20
  rw [mul_assoc,mul_comm (U^(a+3/2))] at h18
  exact ⟨by linarith only [h01,h02,h03],by linarith only [hB,h04,h05],
    by linarith only [hB,h06,h07],by linarith only [hB,h08,h09],
    by linarith only [hB,h08],by linarith only [hB,h10,h11],by linarith only [hB,h07,h06],
    by linarith only [hB,h10,h12],by linarith only [h13,h14,h15],
    by linarith only [h16,h17,h18],by linarith only [h19,h12,h20],by linarith only [h21,h14,h17]⟩

end CriticalCollapse.NonColl
