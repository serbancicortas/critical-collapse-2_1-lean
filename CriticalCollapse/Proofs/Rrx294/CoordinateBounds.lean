module

public import CriticalCollapse.Proofs.Rrx294.Parameters

@[expose] public section
namespace CriticalCollapse.Rrx294
open Set MeasureTheory

/-- Source main-2026-12-04.tex L.2686:
the renormalized outgoing coordinate, on its actual negative source interval. -/
noncomputable def tildeV (eps a T : ℝ) (gammaTrace : ℝ → ℝ) (V : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..V, (2 * T ^ a / gammaTrace s) ^ (eps * (2 - eps))

/-- Graph node P:region-ii-epsilon-part-2-proposition#tilde-v-comparability
(live corrected graph contract):
the exact uniform source lower and upper bounds for the first Jacobian. -/
theorem rrP_coordinateJacobianBounds {A T W G a m eps : ℝ}
    (hA : 1 ≤ A) (hT : 0 < T) (hT1 : T ≤ 1) (hW : 0 ≤ W) (hW1 : W ≤ 1)
    (ha : 0 ≤ a + 2) (hm : 0 ≤ m) (he0 : 0 < eps) (he1 : eps < 1)
    (hcut : T ^ (-2 * eps) = 4)
    (hlo : A⁻¹ * (T ^ (a + 2) + W ^ m) ≤ G)
    (hhi : G ≤ 2 * A * (T ^ (a + 2) + W ^ m)) :
    A⁻¹ * (4 : ℝ) ^ (-(a + 2)) ≤ G ^ (eps * (2 - eps)) ∧
    G ^ (eps * (2 - eps)) ≤ 4 * A := by
  have hAp : 0 < A := by linarith
  have hAi : 0 < A⁻¹ := inv_pos.mpr hAp
  have hAi1 : A⁻¹ ≤ 1 := (inv_le_one₀ hAp).2 hA
  have hs : 0 < eps * (2 - eps) := mul_pos he0 (by linarith)
  have hs1 : eps * (2 - eps) ≤ 1 := by nlinarith [sq_nonneg (eps - 1)]
  have hG0 : 0 < G := by
    have := Real.rpow_pos_of_pos hT (a + 2)
    have := Real.rpow_nonneg hW m
    nlinarith [mul_pos hAi (Real.rpow_pos_of_pos hT (a + 2))]
  have hbase : A⁻¹ * T ^ (a + 2) ≤ G := by
    have := mul_nonneg hAi.le (Real.rpow_nonneg hW m)
    nlinarith
  have hlow := Real.rpow_le_rpow (mul_nonneg hAi.le (Real.rpow_nonneg hT.le _)) hbase hs.le
  rw [Real.mul_rpow hAi.le (Real.rpow_nonneg hT.le _), ← Real.rpow_mul hT.le] at hlow
  have hAiPow : A⁻¹ ≤ (A⁻¹) ^ (eps * (2 - eps)) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hAi hAi1 hs1
  have hTPow : T ^ ((a + 2) * (2 * eps)) ≤ T ^ ((a + 2) * (eps * (2 - eps))) := by
    apply Real.rpow_le_rpow_of_exponent_ge hT hT1
    nlinarith [mul_nonneg ha (sq_nonneg eps)]
  have hscale : T ^ ((a + 2) * (2 * eps)) = (4 : ℝ) ^ (-(a + 2)) := by
    rw [← hcut, ← Real.rpow_mul hT.le]
    congr 1
    ring
  have hlow' : A⁻¹ * (4 : ℝ) ^ (-(a + 2)) ≤ G ^ (eps * (2 - eps)) := by
    rw [← hscale]
    exact (mul_le_mul hAiPow hTPow (Real.rpow_nonneg hT.le _) (Real.rpow_nonneg hAi.le _)).trans hlow
  refine ⟨hlow', ?_⟩
  have hsum : T ^ (a + 2) + W ^ m ≤ 2 := by
    linarith [Real.rpow_le_one hT.le hT1 ha, Real.rpow_le_one hW hW1 hm]
  have hG2 : G ≤ 4 * A := by nlinarith [mul_le_mul_of_nonneg_left hsum hAp.le]
  rcases le_total G 1 with hG1 | hG1
  · exact (Real.rpow_le_one hG0.le hG1 hs.le).trans (by linarith)
  · have hpow : G ^ (eps * (2 - eps)) ≤ G := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hG1 hs1
    linarith

end CriticalCollapse.Rrx294
