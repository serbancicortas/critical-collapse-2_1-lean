module

public import CriticalCollapse.Proofs.Rii283.BulkPowers

@[expose] public section

namespace CriticalCollapse.Riia291

/-- Graph nodes P:main-proposition-region-ii#improve-A1-dV-energy and
#improve-A2-du-energy (arXiv v1 L.1700–1702, L.1663–1665): multiplying the exact
source Fa estimate by |V|^(2n−1) gives precisely the two model monomials
used by the proved chart energy chain. -/
lemma source_weighted_fa_bound {n : ℕ} {x y c C Fa : ℝ}
    (hy : 0 < y) (_hC : 0 ≤ C)
    (hFa : |Fa| ≤ C * (x ^ (1 / 2 - alphaC c) * y ^ (-(n : ℝ)) +
      x ^ (c ^ 2) * y ^ (-2 * (n : ℝ) + 1))) :
    |y ^ (2 * (n : ℝ) - 1) * Fa| ≤
      C * (x ^ (1 / 2 - alphaC c) * y ^ ((n : ℝ) - 1) + x ^ (c ^ 2)) := by
  have h1 : y ^ (2 * (n : ℝ) - 1) * y ^ (-(n : ℝ)) = y ^ ((n : ℝ) - 1) := by
    rw [← Real.rpow_add hy]
    congr 1
    ring
  have h2 : y ^ (2 * (n : ℝ) - 1) * y ^ (-2 * (n : ℝ) + 1) = 1 := by
    rw [← Real.rpow_add hy, show (2 * (n : ℝ) - 1) + (-2 * (n : ℝ) + 1) = 0 by ring,
      Real.rpow_zero]
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hy _)]
  calc
    _ ≤ y ^ (2 * (n : ℝ) - 1) *
        (C * (x ^ (1 / 2 - alphaC c) * y ^ (-(n : ℝ)) + x ^ (c ^ 2) * y ^ (-2 * (n : ℝ) + 1))) :=
      mul_le_mul_of_nonneg_left hFa (Real.rpow_nonneg hy.le _)
    _ = C * (x ^ (1 / 2 - alphaC c) * (y ^ (2 * (n : ℝ) - 1) * y ^ (-(n : ℝ))) +
        x ^ (c ^ 2) * (y ^ (2 * (n : ℝ) - 1) * y ^ (-2 * (n : ℝ) + 1))) := by ring
    _ = _ := by rw [h1, h2, mul_one]

/-- Graph nodes P:main-proposition-region-ii#improve-A1-dV-energy and
#improve-A2-du-energy (arXiv v1 L.1707–1711, L.1672–1675): the canonical parameter
relation cancels the singular |v|^(−c²) term in the weighted outgoing coefficient. -/
lemma source_weighted_outgoing_coefficient_bound {n : ℕ} (hn : 4 ≤ n)
    {x y c C B : ℝ} (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n))
    (hy : 0 < y) (_hC : 0 ≤ C)
    (hB : |B| ≤ C * x ^ (1 - alphaC c) *
      (1 + x ^ (c ^ 2 + 2) * (y ^ (2 * n)) ^ (-c ^ 2))) :
    |y ^ (2 * (n : ℝ) - 1) * B| ≤
      C * x ^ (1 - alphaC c) * (y ^ (2 * (n : ℝ) - 1) + x ^ (c ^ 2 + 2)) := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 2 * (n : ℝ) ≠ 0 := by linarith
  have hrel := (eq_div_iff hn0).1 hc
  have hpower : y ^ (2 * (n : ℝ) - 1) * (y ^ (2 * n)) ^ (-c ^ 2) = 1 := by
    rw [← Real.rpow_natCast y (2 * n), ← Real.rpow_mul hy.le]
    push_cast
    rw [← Real.rpow_add hy]
    have he : (2 * (n : ℝ) - 1) + (2 * (n : ℝ)) * (-c ^ 2) = 0 := by nlinarith only [hrel]
    rw [he, Real.rpow_zero]
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hy _)]
  calc
    _ ≤ y ^ (2 * (n : ℝ) - 1) *
        (C * x ^ (1 - alphaC c) * (1 + x ^ (c ^ 2 + 2) * (y ^ (2 * n)) ^ (-c ^ 2))) :=
      mul_le_mul_of_nonneg_left hB (Real.rpow_nonneg hy.le _)
    _ = C * x ^ (1 - alphaC c) * (y ^ (2 * (n : ℝ) - 1) +
        x ^ (c ^ 2 + 2) * (y ^ (2 * (n : ℝ) - 1) * (y ^ (2 * n)) ^ (-c ^ 2))) := by ring
    _ = _ := by rw [hpower, mul_one]

end CriticalCollapse.Riia291
