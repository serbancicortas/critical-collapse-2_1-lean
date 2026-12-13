module

public import CriticalCollapse.Proofs.Rrx294.Parameters

@[expose] public section
namespace CriticalCollapse.Rrx294
open NCData

/-- Graph node RR-P, item P2:
the real epsilon index has its exact rational formula and source range. -/
theorem rrP_realIndex {n : ℕ} (hn : 4 ≤ n) {eps : ℝ}
    (he0 : 0 ≤ eps) (he1 : eps ≤ 1 / 16) :
    nEps n eps = (n : ℝ) /
      (1 + 2 * (n : ℝ) * eps * (2 - eps) * (1 - 1 / (2 * (n : ℝ)))) ∧
    (n : ℝ) - 4 * (n : ℝ) ^ 2 * eps ≤ nEps n eps ∧
    nEps n eps ≤ (n : ℝ) := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : 0 < (n : ℝ) := by positivity
  have hbase : 0 ≤ 1 - 1 / (2 * (n : ℝ)) := by
    have hh : 1 / (2 * (n : ℝ)) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith
  have hbase1 : 1 - 1 / (2 * (n : ℝ)) ≤ 1 := by
    have hh : 0 ≤ 1 / (2 * (n : ℝ)) := by positivity
    linarith
  let q := 2 * (n : ℝ) * eps * (2 - eps) * (1 - 1 / (2 * (n : ℝ)))
  have hq0 : 0 ≤ q := by
    dsimp [q]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) he0) (by linarith)) hbase
  have hq1 : q ≤ 4 * (n : ℝ) * eps := by
    have hcoef : 0 ≤ 2 * (n : ℝ) * eps * (2 - eps) :=
      mul_nonneg (mul_nonneg (by positivity) he0) (by linarith)
    have hm := mul_le_mul_of_nonneg_left hbase1 hcoef
    dsimp [q]
    nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) by positivity) (sq_nonneg eps)]
  have hden : 0 < 1 + q := by linarith
  have heq : nEps n eps = (n : ℝ) / (1 + q) := by
    unfold nEps q
    field_simp
    ring
  refine ⟨heq, ?_, ?_⟩
  · rw [heq, le_div_iff₀ hden]
    have hqprod := mul_le_mul_of_nonneg_left hq1 hnpos.le
    nlinarith [mul_nonneg (show 0 ≤ 4 * (n : ℝ) ^ 2 * eps by positivity) hq0]
  · rw [heq, div_le_iff₀ hden]
    nlinarith

end CriticalCollapse.Rrx294
