module

public import CriticalCollapse.Proofs.Mgi284.SharpT1
public import CriticalCollapse.Proofs.MgEndB.SourceLowerOrder

@[expose] public section
namespace CriticalCollapse.MgEndB
open Set MeasureTheory

/-- H4MG-CLOSE §2.3: the weighted square of a power majorant, used
before integration of the three actual source summands. -/
theorem source_weighted_square {b ρ p z C : ℝ} (hb : 0 < b)
    (hz : |z| ≤ C * b ^ p) :
    b ^ (2 - ρ) * z ^ 2 ≤ C ^ 2 * b ^ (2 - ρ + 2 * p) := by
  have hC : 0 ≤ C * b ^ p := (abs_nonneg z).trans hz
  have hs : z ^ 2 ≤ (C * b ^ p) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg z) hz 2
  calc
    _ ≤ b ^ (2 - ρ) * (C * b ^ p) ^ 2 :=
      mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg hb.le _)
    _ = C ^ 2 * b ^ (2 - ρ + 2 * p) := by
      rw [mul_pow, ← Real.rpow_mul_natCast hb.le, ← mul_assoc,
        mul_comm (b ^ (2 - ρ)) (C ^ 2), mul_assoc, ← Real.rpow_add hb]
      congr 2
      norm_num
      ring

/-- H4MG-CLOSE L185–196: the two-term T1 estimate after squaring,
with the exact coefficients 8 and 32, before the factor three for G. -/
theorem source_T1_square {b ρ A At L δ c4 wr T1 : ℝ} (hb : 0 < b)
    (hT1 : |T1| ≤ 2 * (3 + A ^ 2) * (A + At) * c4 * b ^ ρ +
      (4 * L / δ) * (A + At) ^ 2 * b ^ (1 + ρ) * |wr|) :
    b ^ (2 - ρ) * T1 ^ 2 ≤
      8 * (3 + A ^ 2) ^ 2 * (A + At) ^ 2 * c4 ^ 2 * b ^ (2 + ρ) +
      32 * L ^ 2 * (A + At) ^ 4 / δ ^ 2 * b ^ (4 + ρ) * wr ^ 2 := by
  let a := 2 * (3 + A ^ 2) * (A + At) * c4 * b ^ ρ
  let d := (4 * L / δ) * (A + At) ^ 2 * b ^ (1 + ρ) * |wr|
  have hsq : T1 ^ 2 ≤ 2 * a ^ 2 + 2 * d ^ 2 := by
    have hh := pow_le_pow_left₀ (abs_nonneg T1) hT1 2
    change |T1| ^ 2 ≤ (a + d) ^ 2 at hh
    rw [sq_abs] at hh
    nlinarith only [hh, sq_nonneg (a-d)]
  have hp1 : b ^ (2-ρ) * (b ^ ρ) ^ 2 = b ^ (2+ρ) := by
    rw [← Real.rpow_mul_natCast hb.le, ← Real.rpow_add hb]
    congr 1; norm_num; ring
  have hp2 : b ^ (2-ρ) * (b ^ (1+ρ)) ^ 2 = b ^ (4+ρ) := by
    rw [← Real.rpow_mul_natCast hb.le, ← Real.rpow_add hb]
    congr 1; norm_num; ring
  calc
    _ ≤ b ^ (2-ρ) * (2*a^2+2*d^2) :=
      mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg hb.le _)
    _ = _ := by
      dsimp only [a,d]
      simp only [mul_pow, div_pow, sq_abs]
      calc
        _ = 8 * (3+A^2)^2 * (A+At)^2 * c4^2 * (b^(2-ρ)*(b^ρ)^2) +
            32*L^2*(A+At)^4/δ^2*(b^(2-ρ)*(b^(1+ρ))^2)*wr^2 := by ring
        _ = _ := by rw [hp1,hp2]

/-- H4MG-CLOSE L186, L198: the T2 square with its exact coefficient. -/
theorem source_T2_square {b ρ c4 Xr T2 : ℝ} (hb : 0 < b)
    (hT2 : |T2| ≤ 6 * c4 * b ^ (2 + ρ / 2) * |Xr|) :
    b ^ (2-ρ) * T2 ^ 2 ≤ 36 * c4 ^ 2 * b ^ 6 * Xr ^ 2 := by
  have hT2' : |T2| ≤ (6*c4*|Xr|)*b^(2+ρ/2) := by nlinarith only [hT2]
  have hh := source_weighted_square (ρ := ρ) hb hT2'
  rw [show 2-ρ+2*(2+ρ/2) = 6 by ring] at hh
  rw [← Real.rpow_natCast b 6]
  convert hh using 1
  simp only [mul_pow,sq_abs]
  ring

/-- H4MG-CLOSE L187: the five-term Cauchy--Schwarz estimate for the
third radial jet. This is scalar algebra, before using the Bondi coefficients. -/
theorem source_five_squares (a b c d e : ℝ) :
    (a+b+c+d+e)^2 ≤ 5*(a^2+b^2+c^2+d^2+e^2) := by
  nlinarith only [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (a-d),sq_nonneg (a-e),
    sq_nonneg (b-c),sq_nonneg (b-d),sq_nonneg (b-e),sq_nonneg (c-d),
    sq_nonneg (c-e),sq_nonneg (d-e)]

end CriticalCollapse.MgEndB
