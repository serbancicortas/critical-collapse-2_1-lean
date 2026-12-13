module

public import CriticalCollapse.Proofs.MgEndB.SourceSquares

@[expose] public section
namespace CriticalCollapse.MgEndB

/-- H4MG-CLOSE L187–188: the T3 weighted square, with the exact five
terms. The jet identity and coefficient bounds are scalar inputs here;
the development-facing application derives them from the Bondi equations. -/
theorem source_T3_square {b ρ A L δ c4 B gb X Xr Xrr gbr gbrr ps gp xi : ℝ}
    (hb : 0 < b) (hc4 : 0 ≤ c4) (hgb : 1 ≤ gb) (hX : |b * X| ≤ A)
    (hB : |B| ≤ c4 * b ^ (3 + ρ / 2))
    (hgr : |gbr| ≤ 2 * L * b / δ)
    (hgrr : |gbrr| ≤ 2 * L * (1 + A ^ 2) / δ)
    (hjet : gb * Xrr = 2 * b ^ (-3/2 : ℝ) * gp - 4 * b ^ (-5/2 : ℝ) * ps -
      2 * xi / b ^ 2 - gbrr * X - 2 * gbr * Xr) :
    b ^ (2-ρ) * (B * Xrr) ^ 2 ≤ 5*c4^2 *
      (4*b^5*gp^2 + 16*b^3*ps^2 + 4*b^4*xi^2 +
        4*L^2*(1+A^2)^2*A^2/δ^2*b^6 + 16*L^2/δ^2*b^10*Xr^2) := by
  have hgb0 : 0 ≤ gb := by linarith only [hgb]
  have hnorm : |B * Xrr| ≤ (c4 * |gb * Xrr|) * b ^ (3+ρ/2) := by
    calc
      _ = |B| * |Xrr| := abs_mul _ _
      _ ≤ (c4*b^(3+ρ/2)) * |Xrr| := mul_le_mul_of_nonneg_right hB (abs_nonneg _)
      _ ≤ (c4*b^(3+ρ/2)) * (gb*|Xrr|) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith only [hgb,abs_nonneg Xrr]
      _ = _ := by rw [abs_mul,abs_of_nonneg hgb0]; ring
  have hw := source_weighted_square (ρ := ρ) hb hnorm
  rw [show 2-ρ+2*(3+ρ/2) = 8 by ring,Real.rpow_ofNat] at hw
  have hw' : b^(2-ρ)*(B*Xrr)^2 ≤ c4^2*(b^4*(gb*Xrr))^2 := by
    convert hw using 1
    simp only [mul_pow,sq_abs]
    ring
  have hp1 : b^4 * b^(-3/2 : ℝ) = b^(5/2 : ℝ) := by
    rw [← Real.rpow_natCast b 4,← Real.rpow_add hb]; congr 1; norm_num
  have hp2 : b^4 * b^(-5/2 : ℝ) = b^(3/2 : ℝ) := by
    rw [← Real.rpow_natCast b 4,← Real.rpow_add hb]; congr 1; norm_num
  have hj : b^4*(gb*Xrr) = 2*b^(5/2 : ℝ)*gp + (-4*b^(3/2 : ℝ)*ps) +
      (-2*b^2*xi) + (-b^4*gbrr*X) + (-2*b^4*gbr*Xr) := by
    rw [hjet]
    have hne := hb.ne'
    calc
      _ = 2*(b^4*b^(-3/2 : ℝ))*gp - 4*(b^4*b^(-5/2 : ℝ))*ps -
          2*b^2*xi - b^4*gbrr*X - 2*b^4*gbr*Xr := by field_simp
      _ = _ := by rw [hp1,hp2]; ring
  have hs := source_five_squares (2*b^(5/2 : ℝ)*gp) (-4*b^(3/2 : ℝ)*ps)
    (-2*b^2*xi) (-b^4*gbrr*X) (-2*b^4*gbr*Xr)
  rw [← hj] at hs
  have hp5 : (b^(5/2 : ℝ))^2 = b^5 := by
    rw [← Real.rpow_mul_natCast hb.le]; norm_num
  have hp3 : (b^(3/2 : ℝ))^2 = b^3 := by
    rw [← Real.rpow_mul_natCast hb.le]; norm_num
  have hX2 : (b*X)^2 ≤ A^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hX 2
  have hg2 : gbrr^2 ≤ (2*L*(1+A^2)/δ)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hgrr 2
  have hgr2 : gbr^2 ≤ (2*L*b/δ)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hgr 2
  have hterm4 : (-b^4*gbrr*X)^2 ≤ 4*L^2*(1+A^2)^2*A^2/δ^2*b^6 := by
    calc
      _ = b^6 * gbrr^2 * (b*X)^2 := by ring
      _ ≤ b^6 * (2*L*(1+A^2)/δ)^2 * A^2 := by
        gcongr
      _ = _ := by ring
  have hterm5 : (-2*b^4*gbr*Xr)^2 ≤ 16*L^2/δ^2*b^10*Xr^2 := by
    calc
      _ = 4*b^8*Xr^2*gbr^2 := by ring
      _ ≤ 4*b^8*Xr^2*(2*L*b/δ)^2 :=
        mul_le_mul_of_nonneg_left hgr2 (by positivity)
      _ = _ := by ring
  have hsum : (b^4*(gb*Xrr))^2 ≤ 5 *
      (4*b^5*gp^2 + 16*b^3*ps^2 + 4*b^4*xi^2 +
        4*L^2*(1+A^2)^2*A^2/δ^2*b^6 + 16*L^2/δ^2*b^10*Xr^2) := by
    calc
      _ ≤ _ := hs
      _ ≤ _ := by
        simp only [mul_pow,hp5,hp3,neg_sq]
        nlinarith only [hterm4,hterm5]
  exact hw'.trans (by convert mul_le_mul_of_nonneg_left hsum (sq_nonneg c4) using 1
                      ring)

end CriticalCollapse.MgEndB
