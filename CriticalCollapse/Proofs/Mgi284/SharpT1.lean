module

public import CriticalCollapse.Proofs.Mgi284.SharpCoefficient

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set MeasureTheory

/-- Graph node `MG-PSI-SOURCE#sharp`, H4MG-CLOSE L185–186: the T₁
pointwise estimate, as scalar algebra applied to the exact B₂ formula and the
H1 and derived coefficient estimates. This helper does not assume a source bound. -/
theorem mgPsiSource_T1_scalar {b ρ A B L δ C gam X wr gu : ℝ}
    (hb : 0 < b) (hδ : 0 < δ) (_hA : 0 ≤ A) (_hB : 0 ≤ B)
    (hL : 0 ≤ L) (hC : 0 ≤ C) (hgam0 : 0 ≤ gam) (hgam : gam ≤ 2 / δ)
    (hX : |b * X| ≤ A) (hXw : |X| ≤ B * b ^ (-1 + ρ / 2))
    (hgu : |gu| ≤ C * b ^ (ρ / 2)) :
    |(3 * L * b * gu + L * b ^ 3 * X ^ 2 * gu + 2 * L * gam * b ^ 3 * X * wr) * X| ≤
      L * (3 + A ^ 2) * B * C * b ^ ρ +
        (4 * L / δ) * B ^ 2 * b ^ (1 + ρ) * |wr| := by
  have hX2 : b ^ 2 * X ^ 2 ≤ A ^ 2 := by
    simpa only [mul_pow,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hX 2
  have hXw2 : X ^ 2 ≤ B ^ 2 * (b ^ (-1 + ρ / 2)) ^ 2 := by
    simpa only [mul_pow,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hXw 2
  have hfirst : L * b * (3 + b ^ 2 * X ^ 2) * |gu| * |X| ≤
      L * b * (3 + A ^ 2) * (C * b ^ (ρ / 2)) * (B * b ^ (-1 + ρ / 2)) := by
    gcongr
  have hsecond : 2 * L * gam * b ^ 3 * X ^ 2 * |wr| ≤
      2 * L * (2 / δ) * b ^ 3 * (B ^ 2 * (b ^ (-1 + ρ / 2)) ^ 2) * |wr| := by
    gcongr
  have hpow1 : b * b ^ (ρ / 2) * b ^ (-1 + ρ / 2) = b ^ ρ := by
    conv_lhs => arg 1; arg 1; rw [← Real.rpow_one b]
    rw [← Real.rpow_add hb,← Real.rpow_add hb]
    congr 1; ring
  have hpow2 : b ^ 3 * (b ^ (-1 + ρ / 2)) ^ 2 = b ^ (1 + ρ) := by
    rw [← Real.rpow_natCast (b ^ (-1 + ρ / 2)) 2,← Real.rpow_mul hb.le,
      ← Real.rpow_natCast b 3,← Real.rpow_add hb]
    congr 1; norm_num; ring
  calc
    _ = |L * b * (3 + b ^ 2 * X ^ 2) * gu * X + 2 * L * gam * b ^ 3 * X ^ 2 * wr| := by
      congr 1; ring
    _ ≤ |L * b * (3 + b ^ 2 * X ^ 2) * gu * X| + |2 * L * gam * b ^ 3 * X ^ 2 * wr| := abs_add_le _ _
    _ = L * b * (3 + b ^ 2 * X ^ 2) * |gu| * |X| + 2 * L * gam * b ^ 3 * X ^ 2 * |wr| := by
      simp only [abs_mul,abs_of_nonneg hL,abs_of_pos hb,abs_of_nonneg hgam0,
        abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num),abs_pow,abs_of_nonneg (show 0 ≤ 3 + b ^ 2 * X ^ 2 by positivity),sq_abs]
    _ ≤ L * b * (3 + A ^ 2) * (C * b ^ (ρ / 2)) * (B * b ^ (-1 + ρ / 2)) +
        2 * L * (2 / δ) * b ^ 3 * (B ^ 2 * (b ^ (-1 + ρ / 2)) ^ 2) * |wr| := add_le_add hfirst hsecond
    _ = _ := by
      calc
        _ = L * (3 + A ^ 2) * B * C * (b * b ^ (ρ / 2) * b ^ (-1 + ρ / 2)) +
            (4 * L / δ) * B ^ 2 * (b ^ 3 * (b ^ (-1 + ρ / 2)) ^ 2) * |wr| := by ring
        _ = _ := by rw [hpow1,hpow2]

end CriticalCollapse.Mgi284
