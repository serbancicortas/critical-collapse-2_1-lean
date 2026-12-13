module

public import CriticalCollapse.Proofs.Energy2.UCVC
public import CriticalCollapse.Proofs.BdFam.Slope

@[expose] public section

namespace CriticalCollapse.BdFam.Full

open Set

/-- The background matching curve in the V chart, arXiv v1 L.1361–1362,
L.1418: u_C(V) = u_C(-|V|^(2n)). This is the verbatim source body used
by the landed Energy2 comparability theorem. -/
noncomputable def backgroundUCurve (n : ℕ) (c Lambda V : ℝ) : ℝ :=
  -((4 : ℝ) ^ (-(c ^ 2 * (-2 - 1 / (2 * c ^ 2))) / (c ^ 2 + c ^ 2 * (c ^ 2 + 1))) *
    |Lambda| ^ (-1 / (c ^ 2 + c ^ 2 * (c ^ 2 + 1))) *
    |-|V| ^ (2 * n)| ^ (c ^ 2 / (c ^ 2 + c ^ 2 * (c ^ 2 + 1))))

/-- Graph node BD-SLOPE, background curve-weight step (arXiv v1 L.1788,
P65-BONDI-DIFFS section 2.2). The singular curve factor is bounded for
|V| <= 1, with its constant fixed before the strip and cone parameters.
The full matching-curve identity is supplied by landed Energy2. -/
theorem background_curve_weight {n : ℕ} (hn : 4 ≤ n) {c Lambda : ℝ}
    (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hLambda : Lambda < 0) :
    ∃ L : ℝ, 0 < L ∧ ∀ V : ℝ, |V| ≤ 1 →
      |V| ^ (n - 1) * |backgroundUCurve n c Lambda V| ^ (-1 / 2 : ℝ) ≤ L := by
  obtain ⟨K, hK, hCurve⟩ := Energy2.abs_uC_rpow_eq n (by omega) c hcn Lambda hLambda
  change ∀ V, |backgroundUCurve n c Lambda V| ^ (2 - c ^ 2 * (c ^ 2 + 1)) = K * |V| at hCurve
  let beta := 2 - c ^ 2 * (c ^ 2 + 1)
  have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hbEq : beta = (6 * (n : ℝ) - 1) / (4 * (n : ℝ) ^ 2) :=
    Energy2.two_sub_alpha_eq n (by omega) c hcn
  have hb : 0 < beta := by rw [hbEq]; exact div_pos (by linarith) (by positivity)
  have hexp : 0 ≤ (n : ℝ) - 1 - 1 / (2 * beta) := by
    have hprod : 1 ≤ ((n : ℝ) - 1) * (2 * beta) := by
      rw [hbEq]
      have hnum : 4 * (n : ℝ) ^ 2 ≤ ((n : ℝ) - 1) * (2 * (6 * (n : ℝ) - 1)) := by nlinarith
      rw [show ((n : ℝ) - 1) * (2 * ((6 * (n : ℝ) - 1) / (4 * (n : ℝ) ^ 2))) =
        (((n : ℝ) - 1) * (2 * (6 * (n : ℝ) - 1))) / (4 * (n : ℝ) ^ 2) by ring]
      apply (le_div_iff₀ (by positivity : 0 < 4 * (n : ℝ) ^ 2)).2
      convert hnum using 1 <;> ring
    have hdiv : 1 / (2 * beta) ≤ (n : ℝ) - 1 := (div_le_iff₀ (by positivity)).2 hprod
    linarith
  refine ⟨K ^ (-1 / (2 * beta)), Real.rpow_pos_of_pos hK _, fun V hV => ?_⟩
  by_cases hz : V = 0
  · subst V
    simp only [abs_zero, zero_pow (by omega : n - 1 ≠ 0), zero_mul]
    positivity
  have hV0 : 0 < |V| := abs_pos.mpr hz
  have huc : 0 < |backgroundUCurve n c Lambda V| := by
    by_contra h
    have hzuc : |backgroundUCurve n c Lambda V| = 0 := le_antisymm (le_of_not_gt h) (abs_nonneg _)
    have he := hCurve V
    rw [hzuc, Real.zero_rpow hb.ne'] at he
    exact (mul_pos hK hV0).ne' he.symm
  have he := congrArg (fun x : ℝ => x ^ (-1 / (2 * beta))) (hCurve V)
  rw [← Real.rpow_mul huc.le, Real.mul_rpow hK.le hV0.le] at he
  have hcancel : beta * (-1 / (2 * beta)) = -1 / 2 := by field_simp
  rw [hcancel] at he
  rw [he, mul_left_comm, ← Real.rpow_natCast, ← Real.rpow_add hV0]
  have hncast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by push_cast [Nat.cast_sub (by omega : 1 ≤ n)]; rfl
  rw [hncast]
  have hp : |V| ^ ((n : ℝ) - 1 + -1 / (2 * beta)) ≤ 1 :=
    Real.rpow_le_one hV0.le hV (by simpa only [neg_div, sub_eq_add_neg] using hexp)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hp
    (Real.rpow_nonneg hK.le (-1 / (2 * beta)))

end CriticalCollapse.BdFam.Full
