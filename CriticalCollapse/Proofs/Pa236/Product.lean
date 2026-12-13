module

public import CriticalCollapse.Proofs.Pa236.Weights

@[expose] public section
namespace CriticalCollapse.Pa236
open Set

/-- Graph node P52G-PA (P52-GAPS L73–74): the within-interval Leibniz
formula preserves the weighted outgoing scale, including order zero. -/
theorem p52gPa_product_bound {n : ℕ} {J : Set ℝ} {v A B S R t : ℝ}
    {f g : ℝ → ℝ} (hJ : UniqueDiffOn ℝ J) (hv : v ∈ J)
    (hf : ContDiffOn ℝ n f J) (hg : ContDiffOn ℝ n g J)
    (_ht : 0 ≤ t)
    (hfb : ∀ j ≤ n, |iteratedDerivWithin j f J v| ≤ A*S*t^j)
    (hgb : ∀ j ≤ n, |iteratedDerivWithin j g J v| ≤ B*R*t^j) :
    |iteratedDerivWithin n (f*g) J v| ≤
      (∑ i ∈ Finset.range (n+1), (n.choose i : ℝ)) * A * B * S * R * t^n := by
  rw [iteratedDerivWithin_mul hv hJ (hf v hv) (hg v hv)]
  calc
    |∑ i ∈ Finset.range (n+1),
        (n.choose i : ℝ) * iteratedDerivWithin i f J v *
          iteratedDerivWithin (n-i) g J v| ≤
        ∑ i ∈ Finset.range (n+1),
          |(n.choose i : ℝ) * iteratedDerivWithin i f J v *
            iteratedDerivWithin (n-i) g J v| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * (A*B*S*R*t^n) := by
      apply Finset.sum_le_sum
      intro i hi
      have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have hfa := hfb i hin
      have hga := hgb (n-i) (Nat.sub_le _ _)
      calc
        (n.choose i : ℝ) * |iteratedDerivWithin i f J v| *
            |iteratedDerivWithin (n-i) g J v| ≤
            (n.choose i : ℝ) * (A*S*t^i) * (B*R*t^(n-i)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hfa (Nat.cast_nonneg _)) hga
            (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ((abs_nonneg _).trans hfa))
        _ = (n.choose i : ℝ) * (A*B*S*R*t^n) := by
          rw [show t^n = t^i*t^(n-i) by rw [← pow_add, Nat.add_sub_of_le hin]]
          ring
    _ = _ := by rw [← Finset.sum_mul]; ring

end CriticalCollapse.Pa236
