module

public import CriticalCollapse.Proofs.CovRootA.Elementary

@[expose] public section

namespace CriticalCollapse.CovRootA

open Set Elem

/-- COV-V6, explicit
common-width part: the source coefficient is positive and at most one; its
half-width lies strictly inside both the background width and every perturbed
existence width satisfying the source uniform ratio bound. This is the repaired
fixed-width reading of arXiv v1 L.2875, independent of cone and epsilon. -/
theorem covV6_commonWidth {n : ℕ} {κ C_E V0 uIn : ℝ}
    (hκ : 0 < κ) (hCE : 0 < C_E) (hV0 : 0 < V0)
    {E : ℝ → Set ℝ} {width : ℝ → ℝ → ℝ}
    (hRatio : ∀ u1 ∈ Ico uIn 0, ∀ ε ∈ E u1,
      min (1 : ℝ) (κ / (2 * C_E)) * (4 : ℝ) ^ (-(b0c n ^ 2 + 2)) * V0 ≤ width u1 ε) :
    let κ1 := min (1 : ℝ) (κ / (2 * C_E)) * (4 : ℝ) ^ (-(b0c n ^ 2 + 2))
    let V6 := V0
    let Vsharp := min (κ1 * V0 / 2) V6
    0 < κ1 ∧ κ1 ≤ 1 ∧ Vsharp = κ1 * V0 / 2 ∧
    0 < Vsharp ∧ Vsharp < V6 ∧
    ∀ u1 ∈ Ico uIn 0, ∀ ε ∈ E u1, Vsharp < width u1 ε := by
  intro κ1 V6 Vsharp
  have hm : 0 < min (1 : ℝ) (κ / (2 * C_E)) := lt_min zero_lt_one (by positivity)
  have hp : 0 < (4 : ℝ) ^ (-(b0c n ^ 2 + 2)) := Real.rpow_pos_of_pos (by norm_num) _
  have hk : 0 < κ1 := mul_pos hm hp
  have hk1 : κ1 ≤ 1 := by
    have hh := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num : (1 : ℝ) ≤ 4)
      (by linarith [sq_nonneg (b0c n)] : -(b0c n ^ 2 + 2) ≤ 0)
    exact (mul_le_mul (min_le_left _ _) hh hp.le (by norm_num : (0 : ℝ) ≤ 1)).trans_eq (by ring)
  have hkv : 0 < κ1 * V0 := mul_pos hk hV0
  have hlt : κ1 * V0 / 2 < V0 := by nlinarith [mul_le_mul_of_nonneg_right hk1 hV0.le]
  have he : Vsharp = κ1 * V0 / 2 := min_eq_left hlt.le
  refine ⟨hk,hk1,he,?_,?_,?_⟩
  · rw [he]; positivity
  · exact he ▸ hlt
  · intro u1 hu1 ε hε
    rw [he]
    have hh : κ1 * V0 ≤ width u1 ε := hRatio u1 hu1 ε hε
    linarith

end CriticalCollapse.CovRootA
