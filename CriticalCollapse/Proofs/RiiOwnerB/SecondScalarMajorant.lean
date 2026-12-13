module

public import CriticalCollapse.Proofs.RiiOwnerB.SecondScalarIntegrand
public import CriticalCollapse.Proofs.RiiOwnerB.ScalarPointwise

@[expose] public section

namespace CriticalCollapse.RiiOwnerB

/-- Graph node RII-D2PHI (RII-MAIN-GAPS §7.2, T1): the inverse cubic
radius factor is bounded using the source radius comparison. -/
theorem inverse_radius_three_halves_le {X r : ℝ} (hX : 0 < X) (hr : X / 4 ≤ r) :
    1 / (4 * r * Real.sqrt r) ≤ 2 * X ^ (-(3 / 2) : ℝ) := by
  have hrp : 0 < r := (by positivity : 0 < X / 4).trans_le hr
  have hi : 1 / (2 * r) ≤ 2 * X ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one]
    apply (div_le_iff₀ (by positivity : 0 < 2 * r)).2
    have H : X ≤ 4 * r := by linarith
    field_simp
    nlinarith only [H]
  have H := mul_le_mul hi (inverse_sqrt_radius_le hX hr)
    (by positivity : 0 ≤ 1 / (2 * Real.sqrt r)) (by positivity : 0 ≤ 2 * X ^ (-1 : ℝ))
  calc
    _ = (1 / (2 * r)) * (1 / (2 * Real.sqrt r)) := by ring
    _ ≤ _ := H
    _ = _ := by
      rw [mul_assoc, ← Real.rpow_add hX]
      norm_num

/-- Graph node RII-D2PHI (RII-MAIN-GAPS §7.2): the actual three-term
integrand is bounded by exactly the seven source monomials. The coefficient
uses only the three supplied source estimate coefficients. -/
theorem secondScalar_pointwise_majorant {X Y q N r h hp p pv C A B M : ℝ}
    (hX : 0 < X) (hY : 0 < Y) (hr : X / 4 ≤ r)
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hh : |h| ≤ C * (X ^ (q + 2) + Y ^ (2 * N - 1)))
    (hhp : |hp| ≤ C * (X ^ (2 * q + 3) + X ^ (q + 2) * M + Y ^ (2 * N - 2)))
    (hpu : |p| ≤ A * X ^ (-1 : ℝ))
    (hpv : |pv| ≤ B * (Y ^ (N - 1) * X ^ (-(3 / 2) : ℝ) + X ^ q)) :
    |-(h ^ 2 * p) / (4 * r * Real.sqrt r) + hp * p / (2 * Real.sqrt r) +
      h * pv / (2 * Real.sqrt r)| ≤
      (4 * C ^ 2 * A + C * A + C * B) *
        (X ^ (2 * q + 3 / 2) + Y ^ (4 * N - 2) * X ^ (-(5 / 2) : ℝ) +
          M * X ^ (q + 1 / 2) + Y ^ (2 * N - 2) * X ^ (-(3 / 2) : ℝ) +
          Y ^ (N - 1) * X ^ q + Y ^ (3 * N - 2) * X ^ (-2 : ℝ) +
          Y ^ (2 * N - 1) * X ^ (q - 1 / 2)) := by
  have hrp : 0 < r := (by positivity : 0 < X / 4).trans_le hr
  have hs : 0 < Real.sqrt r := Real.sqrt_pos.mpr hrp
  have habs : h ^ 2 ≤ C ^ 2 * (2 * (X ^ (q + 2)) ^ 2 + 2 * (Y ^ (2 * N - 1)) ^ 2) := by
    have H := sq_le_sq₀ (abs_nonneg h) (by positivity) |>.2 hh
    rw [sq_abs, mul_pow] at H
    have H' := mul_le_mul_of_nonneg_left
      (sq_nonneg (X ^ (q + 2) - Y ^ (2 * N - 1))) (sq_nonneg C)
    nlinarith only [H, H']
  have h₁ : |-(h ^ 2 * p) / (4 * r * Real.sqrt r)| ≤
      4 * C ^ 2 * A * (X ^ (2 * q + 3 / 2) + Y ^ (4 * N - 2) * X ^ (-(5 / 2) : ℝ)) := by
    rw [abs_div, abs_neg, abs_mul, abs_pow, sq_abs, abs_of_pos (by positivity : 0 < 4 * r * Real.sqrt r)]
    have H := mul_le_mul
      (mul_le_mul habs hpu (abs_nonneg _) (by positivity))
      (inverse_radius_three_halves_le hX hr) (by positivity) (by positivity)
    rw [← div_eq_mul_one_div] at H
    apply H.trans_eq
    calc
      _ = 4 * C ^ 2 * A *
          (X ^ (q + 2) * X ^ (q + 2) * X ^ (-1 : ℝ) * X ^ (-(3 / 2) : ℝ) +
            (Y ^ (2 * N - 1) * Y ^ (2 * N - 1)) * (X ^ (-1 : ℝ) * X ^ (-(3 / 2) : ℝ))) := by ring
      _ = _ := by
        simp only [← Real.rpow_add hX, ← Real.rpow_add hY]
        ring_nf
  have h₂ : |hp * p / (2 * Real.sqrt r)| ≤ C * A *
      (X ^ (2 * q + 3 / 2) + M * X ^ (q + 1 / 2) + Y ^ (2 * N - 2) * X ^ (-(3 / 2) : ℝ)) := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.sqrt r)]
    have H := mul_le_mul (mul_le_mul hhp hpu (abs_nonneg _) (by positivity))
      (inverse_sqrt_radius_le hX hr) (by positivity) (by positivity)
    rw [← div_eq_mul_one_div] at H
    apply H.trans_eq
    calc
      _ = C * A *
          (X ^ (2 * q + 3) * X ^ (-1 : ℝ) * X ^ (-(1 / 2) : ℝ) +
            M * (X ^ (q + 2) * X ^ (-1 : ℝ) * X ^ (-(1 / 2) : ℝ)) +
            Y ^ (2 * N - 2) * (X ^ (-1 : ℝ) * X ^ (-(1 / 2) : ℝ))) := by ring
      _ = _ := by
        simp only [← Real.rpow_add hX]
        ring_nf
  have h₃ : |h * pv / (2 * Real.sqrt r)| ≤ C * B *
      (Y ^ (N - 1) * X ^ q + X ^ (2 * q + 3 / 2) +
        Y ^ (3 * N - 2) * X ^ (-2 : ℝ) + Y ^ (2 * N - 1) * X ^ (q - 1 / 2)) := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.sqrt r)]
    have H := mul_le_mul (mul_le_mul hh hpv (abs_nonneg _) (by positivity))
      (inverse_sqrt_radius_le hX hr) (by positivity) (by positivity)
    rw [← div_eq_mul_one_div] at H
    apply H.trans_eq
    calc
      _ = C * B *
          (Y ^ (N - 1) * (X ^ (q + 2) * X ^ (-(3 / 2) : ℝ) * X ^ (-(1 / 2) : ℝ)) +
            X ^ (q + 2) * X ^ q * X ^ (-(1 / 2) : ℝ) +
            (Y ^ (2 * N - 1) * Y ^ (N - 1)) * (X ^ (-(3 / 2) : ℝ) * X ^ (-(1 / 2) : ℝ)) +
            Y ^ (2 * N - 1) * (X ^ q * X ^ (-(1 / 2) : ℝ))) := by ring
      _ = _ := by
        simp only [← Real.rpow_add hX, ← Real.rpow_add hY]
        ring_nf
  apply ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)).trans
  apply (add_le_add (add_le_add h₁ h₂) h₃).trans
  nlinarith [mul_nonneg (by positivity : 0 ≤ 4 * C ^ 2 * A)
    (by positivity : 0 ≤ M * X ^ (q + 1 / 2) + Y ^ (2 * N - 2) * X ^ (-(3 / 2) : ℝ) +
      Y ^ (N - 1) * X ^ q + Y ^ (3 * N - 2) * X ^ (-2 : ℝ) + Y ^ (2 * N - 1) * X ^ (q - 1 / 2)),
    mul_nonneg (by positivity : 0 ≤ C * A)
    (by positivity : 0 ≤ Y ^ (4 * N - 2) * X ^ (-(5 / 2) : ℝ) + Y ^ (N - 1) * X ^ q +
      Y ^ (3 * N - 2) * X ^ (-2 : ℝ) + Y ^ (2 * N - 1) * X ^ (q - 1 / 2)),
    mul_nonneg (by positivity : 0 ≤ C * B)
    (by positivity : 0 ≤ Y ^ (4 * N - 2) * X ^ (-(5 / 2) : ℝ) + M * X ^ (q + 1 / 2) +
      Y ^ (2 * N - 2) * X ^ (-(3 / 2) : ℝ))]

end CriticalCollapse.RiiOwnerB
