module

public import CriticalCollapse.Proofs.RrChainB.Chart

@[expose] public section

namespace CriticalCollapse.NonColl

open Set RrChainB

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4 and RR-64-B-C23 §3.1).
The negative normalized upper endpoint gives a positive lower bound
for the corrected outgoing scale. The original power coordinate in
the overlap controls the matching-curve scale throughout the band. -/
theorem seamC3S1_correctedScaleBox
    {uIn uEnd Vlo Vend K β : ℝ} {H : ℝ → ℝ}
    (huEnd : uEnd < 0) (hVend : Vend < 0) (hK : 0 < K) (hβ : 0 < β)
    (hH : ContinuousOn H (Icc Vlo Vend))
    (hHsmall : ∀ v ∈ Icc Vlo Vend, |H v| ≤ Real.log 2) :
    let χ := renormalizedV H Vend
    let curveU := fun v : ℝ => -(|v|/K)^(1/β)
    0 < -uEnd ∧ 0 < |Vend|/2 ∧ 0 < (|Vend|/K)^(1/β) ∧
    ∀ u ∈ Icc uIn uEnd, ∀ v ∈ Icc Vlo Vend,
      |u| ∈ Icc (-uEnd) (-uIn) ∧
      |χ v| ∈ Icc (|Vend|/2) (2*|Vlo|) ∧
      |curveU v| ∈ Icc ((|Vend|/K)^(1/β)) ((|Vlo|/K)^(1/β)) := by
  intro χ curveU
  have hExp : 0 ≤ 1/β := (one_div_pos.mpr hβ).le
  have hVendAbs : 0 < |Vend| := abs_pos.mpr hVend.ne
  refine ⟨neg_pos.mpr huEnd,half_pos hVendAbs,
    Real.rpow_pos_of_pos (div_pos hVendAbs hK) _,?_⟩
  intro u hu v hv
  have huNeg := hu.2.trans_lt huEnd
  have hvNeg := hv.2.trans_lt hVend
  have hvlo : |Vend| ≤ |v| := by
    rw [abs_of_neg hVend,abs_of_neg hvNeg]
    exact neg_le_neg hv.2
  have hvhi : |v| ≤ |Vlo| := by
    rw [abs_of_neg hvNeg,abs_of_neg (hv.1.trans_lt hvNeg)]
    exact neg_le_neg hv.1
  have hChart := rrF1ChDef_comparability hVend.le hv hH hHsmall
  have hCurve : |curveU v| = (|v|/K)^(1/β) := by
    dsimp [curveU]
    rw [abs_neg,abs_of_nonneg (Real.rpow_nonneg (div_nonneg (abs_nonneg _) hK.le) _)]
  rw [hCurve,abs_of_neg huNeg]
  refine ⟨⟨neg_le_neg hu.2,neg_le_neg hu.1⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · exact (by linarith only [hvlo] : |Vend|/2 ≤ (1/2:ℝ)*|v|).trans hChart.1
  · exact hChart.2.trans (mul_le_mul_of_nonneg_left hvhi (by norm_num))
  · exact Real.rpow_le_rpow (div_nonneg (abs_nonneg _) hK.le)
      (div_le_div_of_nonneg_right hvlo hK.le) hExp
  · exact Real.rpow_le_rpow (div_nonneg (abs_nonneg _) hK.le)
      (div_le_div_of_nonneg_right hvhi hK.le) hExp

end CriticalCollapse.NonColl
