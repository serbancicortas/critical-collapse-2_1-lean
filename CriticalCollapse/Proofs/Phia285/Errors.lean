module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.Phia285

/-- Graph node `P:dv-phi-a-leading-asymptotic#dv-phi-a-asymptotic` (arXiv v1 L.1518–1520), helper.
Square-root estimate used in the radius normalization in arXiv v1 L.1519. -/
lemma sqrt_relative_error {x B h : ℝ} (hx : 0 ≤ x) (_hB : 0 ≤ B) (_hh : 0 ≤ h)
    (he : |x - 1| ≤ B * h) : |Real.sqrt x - 1| ≤ B * h := by
  have hs := Real.sqrt_nonneg x
  have hsq := Real.sq_sqrt hx
  rw [abs_le] at he ⊢
  constructor <;> nlinarith [mul_nonneg _hB _hh]

/-- Graph node `P:dv-phi-a-leading-asymptotic#dv-phi-a-asymptotic` (arXiv v1 L.1518–1520), helper.
Reciprocal estimate used for the curve derivative `2∂_v r` in arXiv v1 L.1519. -/
lemma inv_relative_error {x B h : ℝ} (hB : 0 ≤ B) (hh : 0 ≤ h)
    (he : |x - 1| ≤ B * h) (hsmall : B * h ≤ 1 / 2) :
    0 < x ∧ |x⁻¹ - 1| ≤ 2 * B * h := by
  have hx : 1 / 2 ≤ x := by linarith [(abs_le.mp he).1]
  refine ⟨by linarith, ?_⟩
  have hxpos : 0 < x := by linarith
  have hident : x⁻¹ - 1 = -(x - 1) / x := by field_simp; ring
  rw [hident, abs_div, abs_neg, abs_of_pos hxpos]
  apply (div_le_iff₀ hxpos).2
  have h0 := mul_nonneg hB hh
  nlinarith

/-- Graph node `P:dv-phi-a-leading-asymptotic#dv-phi-a-asymptotic` (arXiv v1 L.1518–1520), helper.
Multiplication of two relative errors at the common source scale `h ≤ 1`
(arXiv v1 L.1519–1520). -/
lemma mul_relative_error {a b A B h : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hh : 0 ≤ h) (hh1 : h ≤ 1) (ha : |a - 1| ≤ A * h) (hb : |b - 1| ≤ B * h) :
    |a * b - 1| ≤ (A + B + A * B) * h := by
  have hrewrite : a * b - 1 = (a - 1) + (b - 1) + (a - 1) * (b - 1) := by ring
  have hab : |a - 1| * |b - 1| ≤ A * B * h := by
    calc
      |a - 1| * |b - 1| ≤ (A * h) * (B * h) :=
        mul_le_mul ha hb (abs_nonneg _) (mul_nonneg hA hh)
      _ ≤ A * B * h := by nlinarith [mul_nonneg (mul_nonneg hA hB) (mul_nonneg hh (sub_nonneg.mpr hh1))]
  calc
    |a * b - 1| = |(a - 1) + (b - 1) + (a - 1) * (b - 1)| := by rw [hrewrite]
    _ ≤ |a - 1| + |b - 1| + |(a - 1) * (b - 1)| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ A * h + B * h + A * B * h := by rw [abs_mul]; gcongr
    _ = (A + B + A * B) * h := by ring

end CriticalCollapse.Phia285
