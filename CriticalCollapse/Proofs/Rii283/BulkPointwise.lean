module

public import Mathlib

@[expose] public section

namespace CriticalCollapse.Rii283.Bulk

/-- Graph node P:bound-on-j-lemma#bulk-phi-product (arXiv v1 L.1657–1661):
expanding phi=phi_a+psi gives the four literal product terms. The approximate
bounds used here are exactly the bounded versions of the two source leading
asymptotics. -/
lemma source_product_majorant {n : ℕ} {u V fU fV eU eV L : ℝ}
    (hu : u < 0) (hL : 0 ≤ L)
    (hU : |fU - eU| ≤ L * |u| ^ (-(1 : ℝ)))
    (hV : |fV - eV| ≤ L * (|u| ^ (-(1 / 2 : ℝ)) * |V| ^ ((n : ℝ) - 1))) :
    |fU * fV| ≤ (L + 1) ^ 2 *
      (|u| ^ (-(3 / 2 : ℝ)) * |V| ^ ((n : ℝ) - 1) +
        |u| ^ (-(1 / 2 : ℝ)) * |V| ^ ((n : ℝ) - 1) * |eU| +
        |u| ^ (-(1 : ℝ)) * |eV| + |eU * eV|) := by
  let a := |u| ^ (-(1 : ℝ))
  let b := |u| ^ (-(1 / 2 : ℝ)) * |V| ^ ((n : ℝ) - 1)
  have ha : 0 ≤ a := Real.rpow_nonneg (abs_nonneg u) _
  have hb : 0 ≤ b := mul_nonneg (Real.rpow_nonneg (abs_nonneg u) _)
    (Real.rpow_nonneg (abs_nonneg V) _)
  have hfU : |fU| ≤ L * a + |eU| := by
    calc
      |fU| = |(fU - eU) + eU| := by congr 1; ring
      _ ≤ |fU - eU| + |eU| := abs_add_le _ _
      _ ≤ _ := add_le_add hU le_rfl
  have hfV : |fV| ≤ L * b + |eV| := by
    calc
      |fV| = |(fV - eV) + eV| := by congr 1; ring
      _ ≤ |fV - eV| + |eV| := abs_add_le _ _
      _ ≤ _ := add_le_add hV le_rfl
  have hprod := mul_le_mul hfU hfV (abs_nonneg fV) (by positivity : 0 ≤ L * a + |eU|)
  have hL1 : L ≤ (L + 1) ^ 2 := by nlinarith
  have hL2 : L ^ 2 ≤ (L + 1) ^ 2 := by nlinarith
  have h11 : (1 : ℝ) ≤ (L + 1) ^ 2 := by nlinarith
  have h1 := mul_le_mul_of_nonneg_right hL2 (mul_nonneg ha hb)
  have h2 := mul_le_mul_of_nonneg_right hL1 (mul_nonneg hb (abs_nonneg eU))
  have h3 := mul_le_mul_of_nonneg_right hL1 (mul_nonneg ha (abs_nonneg eV))
  have h4 := mul_le_mul_of_nonneg_right h11 (mul_nonneg (abs_nonneg eU) (abs_nonneg eV))
  have hab : a * b = |u| ^ (-(3 / 2 : ℝ)) * |V| ^ ((n : ℝ) - 1) := by
    dsimp [a, b]
    rw [← mul_assoc, ← Real.rpow_add (abs_pos.mpr hu.ne)]
    norm_num
  rw [abs_mul]
  calc
    _ ≤ (L * a + |eU|) * (L * b + |eV|) := hprod
    _ ≤ (L + 1) ^ 2 * (a * b + b * |eU| + a * |eV| + |eU| * |eV|) := by
      nlinarith only [h1, h2, h3, h4]
    _ = _ := by rw [hab, abs_mul]

end CriticalCollapse.Rii283.Bulk
