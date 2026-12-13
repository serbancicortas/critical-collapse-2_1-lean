module

public import CriticalCollapse.Proofs.Phia285.Factor
public import CriticalCollapse.Section4.CoordV

@[expose] public section
namespace CriticalCollapse.Phia285

/-- Graph node `P:dv-phi-a-leading-asymptotic#dv-phi-a-asymptotic`
(arXiv v1 L.1520): the `V = -|v|^(1/(2n))` coordinate factor changes the
leading scalar derivative to `2nc |u|^(-1/2) |V|^(n-1)`. -/
theorem dvPhiAAsymptotic_VLeading {n : ℕ} (hn : 1 ≤ n) {u v c f e : ℝ}
    (hu : u < 0) (hv : v < 0) (hf : f = c / Real.sqrt (u * v) * (1 + e)) :
    2 * (n : ℝ) * |coordV n v| ^ (2 * (n : ℝ) - 1) * f =
      (2 * (n : ℝ) * c) * |u| ^ (-(1 / 2 : ℝ)) *
        |coordV n v| ^ ((n : ℝ) - 1) * (1 + e) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hu0 : 0 < |u| := abs_pos.mpr hu.ne
  have hv0 : 0 < |v| := abs_pos.mpr hv.ne
  have hV : |coordV n v| = |v| ^ (1 / (2 * (n : ℝ))) := by
    unfold coordV
    rw [abs_neg, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  have hV0 : 0 < |coordV n v| := by rw [hV]; positivity
  have hpow : |v| ^ (-(1 / 2 : ℝ)) = |coordV n v| ^ (-(n : ℝ)) := by
    rw [hV, ← Real.rpow_mul hv0.le]
    congr 1
    field_simp
  have hprod : u * v = |u| * |v| := by rw [abs_of_neg hu, abs_of_neg hv]; ring
  have hsqrt : (Real.sqrt (u * v))⁻¹ = |u| ^ (-(1 / 2 : ℝ)) * |v| ^ (-(1 / 2 : ℝ)) := by
    rw [hprod, Real.sqrt_eq_rpow, Real.mul_rpow hu0.le hv0.le, mul_inv,
      ← Real.rpow_neg hu0.le, ← Real.rpow_neg hv0.le]
  have hcombine : |coordV n v| ^ (2 * (n : ℝ) - 1) * |coordV n v| ^ (-(n : ℝ)) =
      |coordV n v| ^ ((n : ℝ) - 1) := by
    rw [← Real.rpow_add hV0]
    congr 1; ring
  rw [hf, div_eq_mul_inv, hsqrt, hpow]
  calc
    _ = (2 * (n : ℝ) * c) * |u| ^ (-(1 / 2 : ℝ)) *
        (|coordV n v| ^ (2 * (n : ℝ) - 1) * |coordV n v| ^ (-(n : ℝ))) * (1 + e) := by ring
    _ = _ := by rw [hcombine]

end CriticalCollapse.Phia285
