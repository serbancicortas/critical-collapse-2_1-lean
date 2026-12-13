module

public import CriticalCollapse.Proofs.RiiOwnerC.PowerKernelIntegral

@[expose] public section

namespace CriticalCollapse.RiiOwnerC

open Set MeasureTheory

/-- One integrated monomial of RII-MAIN-GAPS 7.4. -/
theorem scalarThird_integrated_term_0 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    (∫ x in m..X, x ^ (((-7 / 2 : ℝ) + (2 + q) + (2 + q) + (2 + q)) : ℝ) * Y ^ ((0 + 0 + 0 + 0) : ℝ) * m ^ ((0 + 0 + 0 + 0) : ℝ)) ≤ 8 * (1+K)^(6*N) * (X ^ (3*q+7/2) + Y ^ (2*N-3) * m ^ (-1 : ℝ) + X ^ (q+3/2) * Y ^ (N-2) * m ^ (-1/2 : ℝ)) := by
  intro q
  let beta := (6*N-1)/(4*N^2)
  have hN0 : N ≠ 0 := by linarith
  have hz : 0 ≤ N-4 := by linarith
  have hq : 7/8 ≤ q := by
    dsimp [q]
    rw [le_div_iff₀ (by positivity : (0:ℝ) < 2*N)]
    linarith only [hN]
  have hp := monomial_integral_upper (a := ((-7 / 2 : ℝ) + (2 + q) + (2 + q) + (2 + q))) (b := (0 + 0 + 0 + 0)) (d := (0 + 0 + 0 + 0))
    hm hmX hY.le (by linarith only [hq])
  rw [show (((-7 / 2 : ℝ) + (2 + q) + (2 + q) + (2 + q)) : ℝ) + 1 = (((7 / 2 : ℝ) + (3 * q)) : ℝ) by ring] at hp
  have hb : (0 : ℝ) ≤ (0 + 0 + 0 + 0) := by linarith only [hN]
  have he : 0 ≤ beta * ((0 + 0 + 0 + 0) - 0) + (0 + 0 + 0 + 0) - 0 := by
    have hid : beta * ((0 + 0 + 0 + 0) - 0) + (0 + 0 + 0 + 0) - 0 = 0 / 1 := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have ha : 0 ≤ ((7 / 2 : ℝ) + (3 * q)) + (beta * ((0 + 0 + 0 + 0) - 0) + (0 + 0 + 0 + 0) - 0) - ((7 / 2 : ℝ) + (3 * q)) := by
    have hid : ((7 / 2 : ℝ) + (3 * q)) + (beta * ((0 + 0 + 0 + 0) - 0) + (0 + 0 + 0 + 0) - 0) - ((7 / 2 : ℝ) + (3 * q)) = 0 / 1 := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have hh := monomial_le_common (a := ((7 / 2 : ℝ) + (3 * q))) (b := (0 + 0 + 0 + 0)) (d := (0 + 0 + 0 + 0))
    (A := ((7 / 2 : ℝ) + (3 * q))) (B := 0) (D := 0) (L := 6*N)
    hX hX1 hY hm hmX hK hcurve hb he (by linarith only [ha]) (by linarith only [hN])
  apply hp.trans
  have ht : X ^ (((7 / 2 : ℝ) + (3 * q)) : ℝ) * Y ^ ((0 + 0 + 0 + 0) : ℝ) * m ^ ((0 + 0 + 0 + 0) : ℝ) ≤ (1+K)^(6*N) * (X ^ (3*q+7/2) + Y ^ (2*N-3) * m ^ (-1 : ℝ) + X ^ (q+3/2) * Y ^ (N-2) * m ^ (-1/2 : ℝ)) := by
    apply hh.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simp only [Real.rpow_zero, mul_one]
    have ht0 : 0 ≤ X^(3*q+7/2) := by positivity
    have ht1 : 0 ≤ Y^(2*N-3)*m^(-1:ℝ) := by positivity
    have ht2 : 0 ≤ X^(q+3/2)*Y^(N-2)*m^(-1/2:ℝ) := by positivity
    ring_nf at ht0 ht1 ht2 ⊢
    linarith only [ht0, ht1, ht2]
  
  have H := mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 8)
  convert H using 1
  ring

/-- One integrated monomial of RII-MAIN-GAPS 7.4. -/
theorem scalarThird_integrated_term_1 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    (∫ x in m..X, x ^ (((-7 / 2 : ℝ) + (2 + q) + (2 + q) + 0) : ℝ) * Y ^ ((0 + 0 + 0 + ((-1) + (2 * N))) : ℝ) * m ^ ((0 + 0 + 0 + 0) : ℝ)) ≤ 8 * (1+K)^(6*N) * (X ^ (3*q+7/2) + Y ^ (2*N-3) * m ^ (-1 : ℝ) + X ^ (q+3/2) * Y ^ (N-2) * m ^ (-1/2 : ℝ)) := by
  intro q
  let beta := (6*N-1)/(4*N^2)
  have hN0 : N ≠ 0 := by linarith
  have hz : 0 ≤ N-4 := by linarith
  have hq : 7/8 ≤ q := by
    dsimp [q]
    rw [le_div_iff₀ (by positivity : (0:ℝ) < 2*N)]
    linarith only [hN]
  have hp := monomial_integral_upper (a := ((-7 / 2 : ℝ) + (2 + q) + (2 + q) + 0)) (b := (0 + 0 + 0 + ((-1) + (2 * N)))) (d := (0 + 0 + 0 + 0))
    hm hmX hY.le (by linarith only [hq])
  rw [show (((-7 / 2 : ℝ) + (2 + q) + (2 + q) + 0) : ℝ) + 1 = (((3 / 2 : ℝ) + (2 * q)) : ℝ) by ring] at hp
  have hb : (((-3) + (2 * N)) : ℝ) ≤ (0 + 0 + 0 + ((-1) + (2 * N))) := by linarith only [hN]
  have he : 0 ≤ beta * ((0 + 0 + 0 + ((-1) + (2 * N))) - ((-3) + (2 * N))) + (0 + 0 + 0 + 0) - (-1) := by
    have hid : beta * ((0 + 0 + 0 + ((-1) + (2 * N))) - ((-3) + (2 * N))) + (0 + 0 + 0 + 0) - (-1) = (55 + (2 * ((N-4) ^ 2)) + (22 * (N-4))) / (2 * (N ^ 2)) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have ha : 0 ≤ ((3 / 2 : ℝ) + (2 * q)) + (beta * ((0 + 0 + 0 + ((-1) + (2 * N))) - ((-3) + (2 * N))) + (0 + 0 + 0 + 0) - (-1)) - 0 := by
    have hid : ((3 / 2 : ℝ) + (2 * q)) + (beta * ((0 + 0 + 0 + ((-1) + (2 * N))) - ((-3) + (2 * N))) + (0 + 0 + 0 + 0) - (-1)) - 0 = (159 + (9 * ((N-4) ^ 2)) + (76 * (N-4))) / (2 * (N ^ 2)) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have hh := monomial_le_common (a := ((3 / 2 : ℝ) + (2 * q))) (b := (0 + 0 + 0 + ((-1) + (2 * N)))) (d := (0 + 0 + 0 + 0))
    (A := 0) (B := ((-3) + (2 * N))) (D := (-1)) (L := 6*N)
    hX hX1 hY hm hmX hK hcurve hb he (by linarith only [ha]) (by linarith only [hN])
  apply hp.trans
  have ht : X ^ (((3 / 2 : ℝ) + (2 * q)) : ℝ) * Y ^ ((0 + 0 + 0 + ((-1) + (2 * N))) : ℝ) * m ^ ((0 + 0 + 0 + 0) : ℝ) ≤ (1+K)^(6*N) * (X ^ (3*q+7/2) + Y ^ (2*N-3) * m ^ (-1 : ℝ) + X ^ (q+3/2) * Y ^ (N-2) * m ^ (-1/2 : ℝ)) := by
    apply hh.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simp only [Real.rpow_zero, one_mul]
    have ht0 : 0 ≤ X^(3*q+7/2) := by positivity
    have ht1 : 0 ≤ Y^(2*N-3)*m^(-1:ℝ) := by positivity
    have ht2 : 0 ≤ X^(q+3/2)*Y^(N-2)*m^(-1/2:ℝ) := by positivity
    ring_nf at ht0 ht1 ht2 ⊢
    linarith only [ht0, ht1, ht2]
  
  have H := mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 8)
  convert H using 1
  ring

/-- One integrated monomial of RII-MAIN-GAPS 7.4. -/
theorem scalarThird_integrated_term_2 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    (∫ x in m..X, x ^ (((-7 / 2 : ℝ) + (2 + q) + 0 + (2 + q)) : ℝ) * Y ^ ((0 + 0 + ((-1) + (2 * N)) + 0) : ℝ) * m ^ ((0 + 0 + 0 + 0) : ℝ)) ≤ 8 * (1+K)^(6*N) * (X ^ (3*q+7/2) + Y ^ (2*N-3) * m ^ (-1 : ℝ) + X ^ (q+3/2) * Y ^ (N-2) * m ^ (-1/2 : ℝ)) := by
  intro q
  let beta := (6*N-1)/(4*N^2)
  have hN0 : N ≠ 0 := by linarith
  have hz : 0 ≤ N-4 := by linarith
  have hq : 7/8 ≤ q := by
    dsimp [q]
    rw [le_div_iff₀ (by positivity : (0:ℝ) < 2*N)]
    linarith only [hN]
  have hp := monomial_integral_upper (a := ((-7 / 2 : ℝ) + (2 + q) + 0 + (2 + q))) (b := (0 + 0 + ((-1) + (2 * N)) + 0)) (d := (0 + 0 + 0 + 0))
    hm hmX hY.le (by linarith only [hq])
  rw [show (((-7 / 2 : ℝ) + (2 + q) + 0 + (2 + q)) : ℝ) + 1 = (((3 / 2 : ℝ) + (2 * q)) : ℝ) by ring] at hp
  have hb : (((-3) + (2 * N)) : ℝ) ≤ (0 + 0 + ((-1) + (2 * N)) + 0) := by linarith only [hN]
  have he : 0 ≤ beta * ((0 + 0 + ((-1) + (2 * N)) + 0) - ((-3) + (2 * N))) + (0 + 0 + 0 + 0) - (-1) := by
    have hid : beta * ((0 + 0 + ((-1) + (2 * N)) + 0) - ((-3) + (2 * N))) + (0 + 0 + 0 + 0) - (-1) = (55 + (2 * ((N-4) ^ 2)) + (22 * (N-4))) / (2 * (N ^ 2)) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have ha : 0 ≤ ((3 / 2 : ℝ) + (2 * q)) + (beta * ((0 + 0 + ((-1) + (2 * N)) + 0) - ((-3) + (2 * N))) + (0 + 0 + 0 + 0) - (-1)) - 0 := by
    have hid : ((3 / 2 : ℝ) + (2 * q)) + (beta * ((0 + 0 + ((-1) + (2 * N)) + 0) - ((-3) + (2 * N))) + (0 + 0 + 0 + 0) - (-1)) - 0 = (159 + (9 * ((N-4) ^ 2)) + (76 * (N-4))) / (2 * (N ^ 2)) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have hh := monomial_le_common (a := ((3 / 2 : ℝ) + (2 * q))) (b := (0 + 0 + ((-1) + (2 * N)) + 0)) (d := (0 + 0 + 0 + 0))
    (A := 0) (B := ((-3) + (2 * N))) (D := (-1)) (L := 6*N)
    hX hX1 hY hm hmX hK hcurve hb he (by linarith only [ha]) (by linarith only [hN])
  apply hp.trans
  have ht : X ^ (((3 / 2 : ℝ) + (2 * q)) : ℝ) * Y ^ ((0 + 0 + ((-1) + (2 * N)) + 0) : ℝ) * m ^ ((0 + 0 + 0 + 0) : ℝ) ≤ (1+K)^(6*N) * (X ^ (3*q+7/2) + Y ^ (2*N-3) * m ^ (-1 : ℝ) + X ^ (q+3/2) * Y ^ (N-2) * m ^ (-1/2 : ℝ)) := by
    apply hh.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simp only [Real.rpow_zero, one_mul]
    have ht0 : 0 ≤ X^(3*q+7/2) := by positivity
    have ht1 : 0 ≤ Y^(2*N-3)*m^(-1:ℝ) := by positivity
    have ht2 : 0 ≤ X^(q+3/2)*Y^(N-2)*m^(-1/2:ℝ) := by positivity
    ring_nf at ht0 ht1 ht2 ⊢
    linarith only [ht0, ht1, ht2]
  
  have H := mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 8)
  convert H using 1
  ring

/-- One integrated monomial of RII-MAIN-GAPS 7.4. -/
theorem scalarThird_integrated_term_3 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    (∫ x in m..X, x ^ (((-7 / 2 : ℝ) + (2 + q) + 0 + 0) : ℝ) * Y ^ ((0 + 0 + ((-1) + (2 * N)) + ((-1) + (2 * N))) : ℝ) * m ^ ((0 + 0 + 0 + 0) : ℝ)) ≤ 8 * (1+K)^(6*N) * (X ^ (3*q+7/2) + Y ^ (2*N-3) * m ^ (-1 : ℝ) + X ^ (q+3/2) * Y ^ (N-2) * m ^ (-1/2 : ℝ)) := by
  intro q
  let beta := (6*N-1)/(4*N^2)
  have hN0 : N ≠ 0 := by linarith
  have hz : 0 ≤ N-4 := by linarith
  have hq : 7/8 ≤ q := by
    dsimp [q]
    rw [le_div_iff₀ (by positivity : (0:ℝ) < 2*N)]
    linarith only [hN]
  have hp := monomial_integral_upper (a := ((-7 / 2 : ℝ) + (2 + q) + 0 + 0)) (b := (0 + 0 + ((-1) + (2 * N)) + ((-1) + (2 * N)))) (d := (0 + 0 + 0 + 0))
    hm hmX hY.le (by linarith only [hq])
  rw [show (((-7 / 2 : ℝ) + (2 + q) + 0 + 0) : ℝ) + 1 = (((-1 / 2 : ℝ) + q) : ℝ) by ring] at hp
  have hb : (((-3) + (2 * N)) : ℝ) ≤ (0 + 0 + ((-1) + (2 * N)) + ((-1) + (2 * N))) := by linarith only [hN]
  have he : 0 ≤ beta * ((0 + 0 + ((-1) + (2 * N)) + ((-1) + (2 * N))) - ((-3) + (2 * N))) + (0 + 0 + 0 + 0) - (-1) := by
    have hid : beta * ((0 + 0 + ((-1) + (2 * N)) + ((-1) + (2 * N))) - ((-3) + (2 * N))) + (0 + 0 + 0 + 0) - (-1) = (271 + (16 * ((N-4) ^ 2)) + (132 * (N-4))) / (4 * (N ^ 2)) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have ha : 0 ≤ ((-1 / 2 : ℝ) + q) + (beta * ((0 + 0 + ((-1) + (2 * N)) + ((-1) + (2 * N))) - ((-3) + (2 * N))) + (0 + 0 + 0 + 0) - (-1)) - 0 := by
    have hid : ((-1 / 2 : ℝ) + q) + (beta * ((0 + 0 + ((-1) + (2 * N)) + ((-1) + (2 * N))) - ((-3) + (2 * N))) + (0 + 0 + 0 + 0) - (-1)) - 0 = (295 + (18 * ((N-4) ^ 2)) + (146 * (N-4))) / (4 * (N ^ 2)) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have hh := monomial_le_common (a := ((-1 / 2 : ℝ) + q)) (b := (0 + 0 + ((-1) + (2 * N)) + ((-1) + (2 * N)))) (d := (0 + 0 + 0 + 0))
    (A := 0) (B := ((-3) + (2 * N))) (D := (-1)) (L := 6*N)
    hX hX1 hY hm hmX hK hcurve hb he (by linarith only [ha]) (by linarith only [hN])
  apply hp.trans
  have ht : X ^ (((-1 / 2 : ℝ) + q) : ℝ) * Y ^ ((0 + 0 + ((-1) + (2 * N)) + ((-1) + (2 * N))) : ℝ) * m ^ ((0 + 0 + 0 + 0) : ℝ) ≤ (1+K)^(6*N) * (X ^ (3*q+7/2) + Y ^ (2*N-3) * m ^ (-1 : ℝ) + X ^ (q+3/2) * Y ^ (N-2) * m ^ (-1/2 : ℝ)) := by
    apply hh.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simp only [Real.rpow_zero, one_mul]
    have ht0 : 0 ≤ X^(3*q+7/2) := by positivity
    have ht1 : 0 ≤ Y^(2*N-3)*m^(-1:ℝ) := by positivity
    have ht2 : 0 ≤ X^(q+3/2)*Y^(N-2)*m^(-1/2:ℝ) := by positivity
    ring_nf at ht0 ht1 ht2 ⊢
    linarith only [ht0, ht1, ht2]
  
  have H := mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 8)
  convert H using 1
  ring

/-- One integrated monomial of RII-MAIN-GAPS 7.4. -/
theorem scalarThird_integrated_term_4 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    (∫ x in m..X, x ^ (((-7 / 2 : ℝ) + 0 + (2 + q) + (2 + q)) : ℝ) * Y ^ ((0 + ((-1) + (2 * N)) + 0 + 0) : ℝ) * m ^ ((0 + 0 + 0 + 0) : ℝ)) ≤ 8 * (1+K)^(6*N) * (X ^ (3*q+7/2) + Y ^ (2*N-3) * m ^ (-1 : ℝ) + X ^ (q+3/2) * Y ^ (N-2) * m ^ (-1/2 : ℝ)) := by
  intro q
  let beta := (6*N-1)/(4*N^2)
  have hN0 : N ≠ 0 := by linarith
  have hz : 0 ≤ N-4 := by linarith
  have hq : 7/8 ≤ q := by
    dsimp [q]
    rw [le_div_iff₀ (by positivity : (0:ℝ) < 2*N)]
    linarith only [hN]
  have hp := monomial_integral_upper (a := ((-7 / 2 : ℝ) + 0 + (2 + q) + (2 + q))) (b := (0 + ((-1) + (2 * N)) + 0 + 0)) (d := (0 + 0 + 0 + 0))
    hm hmX hY.le (by linarith only [hq])
  rw [show (((-7 / 2 : ℝ) + 0 + (2 + q) + (2 + q)) : ℝ) + 1 = (((3 / 2 : ℝ) + (2 * q)) : ℝ) by ring] at hp
  have hb : (((-3) + (2 * N)) : ℝ) ≤ (0 + ((-1) + (2 * N)) + 0 + 0) := by linarith only [hN]
  have he : 0 ≤ beta * ((0 + ((-1) + (2 * N)) + 0 + 0) - ((-3) + (2 * N))) + (0 + 0 + 0 + 0) - (-1) := by
    have hid : beta * ((0 + ((-1) + (2 * N)) + 0 + 0) - ((-3) + (2 * N))) + (0 + 0 + 0 + 0) - (-1) = (55 + (2 * ((N-4) ^ 2)) + (22 * (N-4))) / (2 * (N ^ 2)) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have ha : 0 ≤ ((3 / 2 : ℝ) + (2 * q)) + (beta * ((0 + ((-1) + (2 * N)) + 0 + 0) - ((-3) + (2 * N))) + (0 + 0 + 0 + 0) - (-1)) - 0 := by
    have hid : ((3 / 2 : ℝ) + (2 * q)) + (beta * ((0 + ((-1) + (2 * N)) + 0 + 0) - ((-3) + (2 * N))) + (0 + 0 + 0 + 0) - (-1)) - 0 = (159 + (9 * ((N-4) ^ 2)) + (76 * (N-4))) / (2 * (N ^ 2)) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have hh := monomial_le_common (a := ((3 / 2 : ℝ) + (2 * q))) (b := (0 + ((-1) + (2 * N)) + 0 + 0)) (d := (0 + 0 + 0 + 0))
    (A := 0) (B := ((-3) + (2 * N))) (D := (-1)) (L := 6*N)
    hX hX1 hY hm hmX hK hcurve hb he (by linarith only [ha]) (by linarith only [hN])
  apply hp.trans
  have ht : X ^ (((3 / 2 : ℝ) + (2 * q)) : ℝ) * Y ^ ((0 + ((-1) + (2 * N)) + 0 + 0) : ℝ) * m ^ ((0 + 0 + 0 + 0) : ℝ) ≤ (1+K)^(6*N) * (X ^ (3*q+7/2) + Y ^ (2*N-3) * m ^ (-1 : ℝ) + X ^ (q+3/2) * Y ^ (N-2) * m ^ (-1/2 : ℝ)) := by
    apply hh.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simp only [Real.rpow_zero, one_mul]
    have ht0 : 0 ≤ X^(3*q+7/2) := by positivity
    have ht1 : 0 ≤ Y^(2*N-3)*m^(-1:ℝ) := by positivity
    have ht2 : 0 ≤ X^(q+3/2)*Y^(N-2)*m^(-1/2:ℝ) := by positivity
    ring_nf at ht0 ht1 ht2 ⊢
    linarith only [ht0, ht1, ht2]
  
  have H := mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 8)
  convert H using 1
  ring

/-- One integrated monomial of RII-MAIN-GAPS 7.4. -/
theorem scalarThird_integrated_term_5 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    (∫ x in m..X, x ^ (((-7 / 2 : ℝ) + 0 + (2 + q) + 0) : ℝ) * Y ^ ((0 + ((-1) + (2 * N)) + 0 + ((-1) + (2 * N))) : ℝ) * m ^ ((0 + 0 + 0 + 0) : ℝ)) ≤ 8 * (1+K)^(6*N) * (X ^ (3*q+7/2) + Y ^ (2*N-3) * m ^ (-1 : ℝ) + X ^ (q+3/2) * Y ^ (N-2) * m ^ (-1/2 : ℝ)) := by
  intro q
  let beta := (6*N-1)/(4*N^2)
  have hN0 : N ≠ 0 := by linarith
  have hz : 0 ≤ N-4 := by linarith
  have hq : 7/8 ≤ q := by
    dsimp [q]
    rw [le_div_iff₀ (by positivity : (0:ℝ) < 2*N)]
    linarith only [hN]
  have hp := monomial_integral_upper (a := ((-7 / 2 : ℝ) + 0 + (2 + q) + 0)) (b := (0 + ((-1) + (2 * N)) + 0 + ((-1) + (2 * N)))) (d := (0 + 0 + 0 + 0))
    hm hmX hY.le (by linarith only [hq])
  rw [show (((-7 / 2 : ℝ) + 0 + (2 + q) + 0) : ℝ) + 1 = (((-1 / 2 : ℝ) + q) : ℝ) by ring] at hp
  have hb : (((-3) + (2 * N)) : ℝ) ≤ (0 + ((-1) + (2 * N)) + 0 + ((-1) + (2 * N))) := by linarith only [hN]
  have he : 0 ≤ beta * ((0 + ((-1) + (2 * N)) + 0 + ((-1) + (2 * N))) - ((-3) + (2 * N))) + (0 + 0 + 0 + 0) - (-1) := by
    have hid : beta * ((0 + ((-1) + (2 * N)) + 0 + ((-1) + (2 * N))) - ((-3) + (2 * N))) + (0 + 0 + 0 + 0) - (-1) = (271 + (16 * ((N-4) ^ 2)) + (132 * (N-4))) / (4 * (N ^ 2)) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have ha : 0 ≤ ((-1 / 2 : ℝ) + q) + (beta * ((0 + ((-1) + (2 * N)) + 0 + ((-1) + (2 * N))) - ((-3) + (2 * N))) + (0 + 0 + 0 + 0) - (-1)) - 0 := by
    have hid : ((-1 / 2 : ℝ) + q) + (beta * ((0 + ((-1) + (2 * N)) + 0 + ((-1) + (2 * N))) - ((-3) + (2 * N))) + (0 + 0 + 0 + 0) - (-1)) - 0 = (295 + (18 * ((N-4) ^ 2)) + (146 * (N-4))) / (4 * (N ^ 2)) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have hh := monomial_le_common (a := ((-1 / 2 : ℝ) + q)) (b := (0 + ((-1) + (2 * N)) + 0 + ((-1) + (2 * N)))) (d := (0 + 0 + 0 + 0))
    (A := 0) (B := ((-3) + (2 * N))) (D := (-1)) (L := 6*N)
    hX hX1 hY hm hmX hK hcurve hb he (by linarith only [ha]) (by linarith only [hN])
  apply hp.trans
  have ht : X ^ (((-1 / 2 : ℝ) + q) : ℝ) * Y ^ ((0 + ((-1) + (2 * N)) + 0 + ((-1) + (2 * N))) : ℝ) * m ^ ((0 + 0 + 0 + 0) : ℝ) ≤ (1+K)^(6*N) * (X ^ (3*q+7/2) + Y ^ (2*N-3) * m ^ (-1 : ℝ) + X ^ (q+3/2) * Y ^ (N-2) * m ^ (-1/2 : ℝ)) := by
    apply hh.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simp only [Real.rpow_zero, one_mul]
    have ht0 : 0 ≤ X^(3*q+7/2) := by positivity
    have ht1 : 0 ≤ Y^(2*N-3)*m^(-1:ℝ) := by positivity
    have ht2 : 0 ≤ X^(q+3/2)*Y^(N-2)*m^(-1/2:ℝ) := by positivity
    ring_nf at ht0 ht1 ht2 ⊢
    linarith only [ht0, ht1, ht2]
  
  have H := mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 8)
  convert H using 1
  ring

/-- One integrated monomial of RII-MAIN-GAPS 7.4. -/
theorem scalarThird_integrated_term_6 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    (∫ x in m..X, x ^ (((-7 / 2 : ℝ) + 0 + 0 + (2 + q)) : ℝ) * Y ^ ((0 + ((-1) + (2 * N)) + ((-1) + (2 * N)) + 0) : ℝ) * m ^ ((0 + 0 + 0 + 0) : ℝ)) ≤ 8 * (1+K)^(6*N) * (X ^ (3*q+7/2) + Y ^ (2*N-3) * m ^ (-1 : ℝ) + X ^ (q+3/2) * Y ^ (N-2) * m ^ (-1/2 : ℝ)) := by
  intro q
  let beta := (6*N-1)/(4*N^2)
  have hN0 : N ≠ 0 := by linarith
  have hz : 0 ≤ N-4 := by linarith
  have hq : 7/8 ≤ q := by
    dsimp [q]
    rw [le_div_iff₀ (by positivity : (0:ℝ) < 2*N)]
    linarith only [hN]
  have hp := monomial_integral_upper (a := ((-7 / 2 : ℝ) + 0 + 0 + (2 + q))) (b := (0 + ((-1) + (2 * N)) + ((-1) + (2 * N)) + 0)) (d := (0 + 0 + 0 + 0))
    hm hmX hY.le (by linarith only [hq])
  rw [show (((-7 / 2 : ℝ) + 0 + 0 + (2 + q)) : ℝ) + 1 = (((-1 / 2 : ℝ) + q) : ℝ) by ring] at hp
  have hb : (((-3) + (2 * N)) : ℝ) ≤ (0 + ((-1) + (2 * N)) + ((-1) + (2 * N)) + 0) := by linarith only [hN]
  have he : 0 ≤ beta * ((0 + ((-1) + (2 * N)) + ((-1) + (2 * N)) + 0) - ((-3) + (2 * N))) + (0 + 0 + 0 + 0) - (-1) := by
    have hid : beta * ((0 + ((-1) + (2 * N)) + ((-1) + (2 * N)) + 0) - ((-3) + (2 * N))) + (0 + 0 + 0 + 0) - (-1) = (271 + (16 * ((N-4) ^ 2)) + (132 * (N-4))) / (4 * (N ^ 2)) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have ha : 0 ≤ ((-1 / 2 : ℝ) + q) + (beta * ((0 + ((-1) + (2 * N)) + ((-1) + (2 * N)) + 0) - ((-3) + (2 * N))) + (0 + 0 + 0 + 0) - (-1)) - 0 := by
    have hid : ((-1 / 2 : ℝ) + q) + (beta * ((0 + ((-1) + (2 * N)) + ((-1) + (2 * N)) + 0) - ((-3) + (2 * N))) + (0 + 0 + 0 + 0) - (-1)) - 0 = (295 + (18 * ((N-4) ^ 2)) + (146 * (N-4))) / (4 * (N ^ 2)) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have hh := monomial_le_common (a := ((-1 / 2 : ℝ) + q)) (b := (0 + ((-1) + (2 * N)) + ((-1) + (2 * N)) + 0)) (d := (0 + 0 + 0 + 0))
    (A := 0) (B := ((-3) + (2 * N))) (D := (-1)) (L := 6*N)
    hX hX1 hY hm hmX hK hcurve hb he (by linarith only [ha]) (by linarith only [hN])
  apply hp.trans
  have ht : X ^ (((-1 / 2 : ℝ) + q) : ℝ) * Y ^ ((0 + ((-1) + (2 * N)) + ((-1) + (2 * N)) + 0) : ℝ) * m ^ ((0 + 0 + 0 + 0) : ℝ) ≤ (1+K)^(6*N) * (X ^ (3*q+7/2) + Y ^ (2*N-3) * m ^ (-1 : ℝ) + X ^ (q+3/2) * Y ^ (N-2) * m ^ (-1/2 : ℝ)) := by
    apply hh.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simp only [Real.rpow_zero, one_mul]
    have ht0 : 0 ≤ X^(3*q+7/2) := by positivity
    have ht1 : 0 ≤ Y^(2*N-3)*m^(-1:ℝ) := by positivity
    have ht2 : 0 ≤ X^(q+3/2)*Y^(N-2)*m^(-1/2:ℝ) := by positivity
    ring_nf at ht0 ht1 ht2 ⊢
    linarith only [ht0, ht1, ht2]
  
  have H := mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 8)
  convert H using 1
  ring

/-- One integrated monomial of RII-MAIN-GAPS 7.4. -/
theorem scalarThird_integrated_term_7 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    (∫ x in m..X, x ^ (((-7 / 2 : ℝ) + 0 + 0 + 0) : ℝ) * Y ^ ((0 + ((-1) + (2 * N)) + ((-1) + (2 * N)) + ((-1) + (2 * N))) : ℝ) * m ^ ((0 + 0 + 0 + 0) : ℝ)) ≤ 8 * (1+K)^(6*N) * (X ^ (3*q+7/2) + Y ^ (2*N-3) * m ^ (-1 : ℝ) + X ^ (q+3/2) * Y ^ (N-2) * m ^ (-1/2 : ℝ)) := by
  intro q
  let beta := (6*N-1)/(4*N^2)
  have hN0 : N ≠ 0 := by linarith
  have hz : 0 ≤ N-4 := by linarith
  have hq : 7/8 ≤ q := by
    dsimp [q]
    rw [le_div_iff₀ (by positivity : (0:ℝ) < 2*N)]
    linarith only [hN]
  have hp := monomial_integral_lower (a := ((-7 / 2 : ℝ) + 0 + 0 + 0)) (b := (0 + ((-1) + (2 * N)) + ((-1) + (2 * N)) + ((-1) + (2 * N)))) (d := (0 + 0 + 0 + 0))
    hm hmX hY.le (by norm_num)
  rw [show (((-7 / 2 : ℝ) + 0 + 0 + 0) : ℝ) + 1 + (0 + 0 + 0 + 0) = ((-5 / 2 : ℝ) : ℝ) by ring] at hp
  have hb : (((-3) + (2 * N)) : ℝ) ≤ (0 + ((-1) + (2 * N)) + ((-1) + (2 * N)) + ((-1) + (2 * N))) := by linarith only [hN]
  have he : 0 ≤ beta * ((0 + ((-1) + (2 * N)) + ((-1) + (2 * N)) + ((-1) + (2 * N))) - ((-3) + (2 * N))) + (-5 / 2 : ℝ) - (-1) := by
    have hid : beta * ((0 + ((-1) + (2 * N)) + ((-1) + (2 * N)) + ((-1) + (2 * N))) - ((-3) + (2 * N))) + (-5 / 2 : ℝ) - (-1) = (34 + (9 * (N-4))) / (2 * N) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have ha : 0 ≤ 0 + (beta * ((0 + ((-1) + (2 * N)) + ((-1) + (2 * N)) + ((-1) + (2 * N))) - ((-3) + (2 * N))) + (-5 / 2 : ℝ) - (-1)) - 0 := by
    have hid : 0 + (beta * ((0 + ((-1) + (2 * N)) + ((-1) + (2 * N)) + ((-1) + (2 * N))) - ((-3) + (2 * N))) + (-5 / 2 : ℝ) - (-1)) - 0 = (34 + (9 * (N-4))) / (2 * N) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have hh := monomial_le_common (a := 0) (b := (0 + ((-1) + (2 * N)) + ((-1) + (2 * N)) + ((-1) + (2 * N)))) (d := (-5 / 2 : ℝ))
    (A := 0) (B := ((-3) + (2 * N))) (D := (-1)) (L := 6*N)
    hX hX1 hY hm hmX hK hcurve hb he (by linarith only [ha]) (by linarith only [hN])
  apply hp.trans
  have ht : X ^ (0 : ℝ) * Y ^ ((0 + ((-1) + (2 * N)) + ((-1) + (2 * N)) + ((-1) + (2 * N))) : ℝ) * m ^ ((-5 / 2 : ℝ) : ℝ) ≤ (1+K)^(6*N) * (X ^ (3*q+7/2) + Y ^ (2*N-3) * m ^ (-1 : ℝ) + X ^ (q+3/2) * Y ^ (N-2) * m ^ (-1/2 : ℝ)) := by
    apply hh.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simp only [Real.rpow_zero, one_mul]
    have ht0 : 0 ≤ X^(3*q+7/2) := by positivity
    have ht1 : 0 ≤ Y^(2*N-3)*m^(-1:ℝ) := by positivity
    have ht2 : 0 ≤ X^(q+3/2)*Y^(N-2)*m^(-1/2:ℝ) := by positivity
    ring_nf at ht0 ht1 ht2 ⊢
    linarith only [ht0, ht1, ht2]
  simp only [Real.rpow_zero, one_mul] at ht
  have H := mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 8)
  convert H using 1
  ring

/-- One integrated monomial of RII-MAIN-GAPS 7.4. -/
theorem scalarThird_integrated_term_8 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    (∫ x in m..X, x ^ (((-5 / 2 : ℝ) + (2 + q) + (3 + (2 * q))) : ℝ) * Y ^ ((0 + 0 + 0) : ℝ) * m ^ ((0 + 0 + 0) : ℝ)) ≤ 8 * (1+K)^(6*N) * (X ^ (3*q+7/2) + Y ^ (2*N-3) * m ^ (-1 : ℝ) + X ^ (q+3/2) * Y ^ (N-2) * m ^ (-1/2 : ℝ)) := by
  intro q
  let beta := (6*N-1)/(4*N^2)
  have hN0 : N ≠ 0 := by linarith
  have hz : 0 ≤ N-4 := by linarith
  have hq : 7/8 ≤ q := by
    dsimp [q]
    rw [le_div_iff₀ (by positivity : (0:ℝ) < 2*N)]
    linarith only [hN]
  have hp := monomial_integral_upper (a := ((-5 / 2 : ℝ) + (2 + q) + (3 + (2 * q)))) (b := (0 + 0 + 0)) (d := (0 + 0 + 0))
    hm hmX hY.le (by linarith only [hq])
  rw [show (((-5 / 2 : ℝ) + (2 + q) + (3 + (2 * q))) : ℝ) + 1 = (((7 / 2 : ℝ) + (3 * q)) : ℝ) by ring] at hp
  have hb : (0 : ℝ) ≤ (0 + 0 + 0) := by linarith only [hN]
  have he : 0 ≤ beta * ((0 + 0 + 0) - 0) + (0 + 0 + 0) - 0 := by
    have hid : beta * ((0 + 0 + 0) - 0) + (0 + 0 + 0) - 0 = 0 / 1 := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have ha : 0 ≤ ((7 / 2 : ℝ) + (3 * q)) + (beta * ((0 + 0 + 0) - 0) + (0 + 0 + 0) - 0) - ((7 / 2 : ℝ) + (3 * q)) := by
    have hid : ((7 / 2 : ℝ) + (3 * q)) + (beta * ((0 + 0 + 0) - 0) + (0 + 0 + 0) - 0) - ((7 / 2 : ℝ) + (3 * q)) = 0 / 1 := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have hh := monomial_le_common (a := ((7 / 2 : ℝ) + (3 * q))) (b := (0 + 0 + 0)) (d := (0 + 0 + 0))
    (A := ((7 / 2 : ℝ) + (3 * q))) (B := 0) (D := 0) (L := 6*N)
    hX hX1 hY hm hmX hK hcurve hb he (by linarith only [ha]) (by linarith only [hN])
  apply hp.trans
  have ht : X ^ (((7 / 2 : ℝ) + (3 * q)) : ℝ) * Y ^ ((0 + 0 + 0) : ℝ) * m ^ ((0 + 0 + 0) : ℝ) ≤ (1+K)^(6*N) * (X ^ (3*q+7/2) + Y ^ (2*N-3) * m ^ (-1 : ℝ) + X ^ (q+3/2) * Y ^ (N-2) * m ^ (-1/2 : ℝ)) := by
    apply hh.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simp only [Real.rpow_zero, mul_one]
    have ht0 : 0 ≤ X^(3*q+7/2) := by positivity
    have ht1 : 0 ≤ Y^(2*N-3)*m^(-1:ℝ) := by positivity
    have ht2 : 0 ≤ X^(q+3/2)*Y^(N-2)*m^(-1/2:ℝ) := by positivity
    ring_nf at ht0 ht1 ht2 ⊢
    linarith only [ht0, ht1, ht2]
  
  have H := mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 8)
  convert H using 1
  ring

/-- One integrated monomial of RII-MAIN-GAPS 7.4. -/
theorem scalarThird_integrated_term_9 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    (∫ x in m..X, x ^ (((-5 / 2 : ℝ) + (2 + q) + (2 + q)) : ℝ) * Y ^ ((0 + 0 + ((-1) + N)) : ℝ) * m ^ ((0 + 0 + (-1 / 2 : ℝ)) : ℝ)) ≤ 8 * (1+K)^(6*N) * (X ^ (3*q+7/2) + Y ^ (2*N-3) * m ^ (-1 : ℝ) + X ^ (q+3/2) * Y ^ (N-2) * m ^ (-1/2 : ℝ)) := by
  intro q
  let beta := (6*N-1)/(4*N^2)
  have hN0 : N ≠ 0 := by linarith
  have hz : 0 ≤ N-4 := by linarith
  have hq : 7/8 ≤ q := by
    dsimp [q]
    rw [le_div_iff₀ (by positivity : (0:ℝ) < 2*N)]
    linarith only [hN]
  have hp := monomial_integral_upper (a := ((-5 / 2 : ℝ) + (2 + q) + (2 + q))) (b := (0 + 0 + ((-1) + N))) (d := (0 + 0 + (-1 / 2 : ℝ)))
    hm hmX hY.le (by linarith only [hq])
  rw [show (((-5 / 2 : ℝ) + (2 + q) + (2 + q)) : ℝ) + 1 = (((5 / 2 : ℝ) + (2 * q)) : ℝ) by ring] at hp
  have hb : (((-2) + N) : ℝ) ≤ (0 + 0 + ((-1) + N)) := by linarith only [hN]
  have he : 0 ≤ beta * ((0 + 0 + ((-1) + N)) - ((-2) + N)) + (0 + 0 + (-1 / 2 : ℝ)) - (-1 / 2 : ℝ) := by
    have hid : beta * ((0 + 0 + ((-1) + N)) - ((-2) + N)) + (0 + 0 + (-1 / 2 : ℝ)) - (-1 / 2 : ℝ) = (23 + (6 * (N-4))) / (4 * (N ^ 2)) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have ha : 0 ≤ ((5 / 2 : ℝ) + (2 * q)) + (beta * ((0 + 0 + ((-1) + N)) - ((-2) + N)) + (0 + 0 + (-1 / 2 : ℝ)) - (-1 / 2 : ℝ)) - ((3 / 2 : ℝ) + q) := by
    have hid : ((5 / 2 : ℝ) + (2 * q)) + (beta * ((0 + 0 + ((-1) + N)) - ((-2) + N)) + (0 + 0 + (-1 / 2 : ℝ)) - (-1 / 2 : ℝ)) - ((3 / 2 : ℝ) + q) = (143 + (8 * ((N-4) ^ 2)) + (68 * (N-4))) / (4 * (N ^ 2)) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have hh := monomial_le_common (a := ((5 / 2 : ℝ) + (2 * q))) (b := (0 + 0 + ((-1) + N))) (d := (0 + 0 + (-1 / 2 : ℝ)))
    (A := ((3 / 2 : ℝ) + q)) (B := ((-2) + N)) (D := (-1 / 2 : ℝ)) (L := 6*N)
    hX hX1 hY hm hmX hK hcurve hb he (by linarith only [ha]) (by linarith only [hN])
  apply hp.trans
  have ht : X ^ (((5 / 2 : ℝ) + (2 * q)) : ℝ) * Y ^ ((0 + 0 + ((-1) + N)) : ℝ) * m ^ ((0 + 0 + (-1 / 2 : ℝ)) : ℝ) ≤ (1+K)^(6*N) * (X ^ (3*q+7/2) + Y ^ (2*N-3) * m ^ (-1 : ℝ) + X ^ (q+3/2) * Y ^ (N-2) * m ^ (-1/2 : ℝ)) := by
    apply hh.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    
    have ht0 : 0 ≤ X^(3*q+7/2) := by positivity
    have ht1 : 0 ≤ Y^(2*N-3)*m^(-1:ℝ) := by positivity
    have ht2 : 0 ≤ X^(q+3/2)*Y^(N-2)*m^(-1/2:ℝ) := by positivity
    ring_nf at ht0 ht1 ht2 ⊢
    linarith only [ht0, ht1, ht2]
  
  have H := mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 8)
  convert H using 1
  ring

/-- One integrated monomial of RII-MAIN-GAPS 7.4. -/
theorem scalarThird_integrated_term_10 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    (∫ x in m..X, x ^ (((-5 / 2 : ℝ) + (2 + q) + 0) : ℝ) * Y ^ ((0 + 0 + ((-2) + (2 * N))) : ℝ) * m ^ ((0 + 0 + 0) : ℝ)) ≤ 8 * (1+K)^(6*N) * (X ^ (3*q+7/2) + Y ^ (2*N-3) * m ^ (-1 : ℝ) + X ^ (q+3/2) * Y ^ (N-2) * m ^ (-1/2 : ℝ)) := by
  intro q
  let beta := (6*N-1)/(4*N^2)
  have hN0 : N ≠ 0 := by linarith
  have hz : 0 ≤ N-4 := by linarith
  have hq : 7/8 ≤ q := by
    dsimp [q]
    rw [le_div_iff₀ (by positivity : (0:ℝ) < 2*N)]
    linarith only [hN]
  have hp := monomial_integral_upper (a := ((-5 / 2 : ℝ) + (2 + q) + 0)) (b := (0 + 0 + ((-2) + (2 * N)))) (d := (0 + 0 + 0))
    hm hmX hY.le (by linarith only [hq])
  rw [show (((-5 / 2 : ℝ) + (2 + q) + 0) : ℝ) + 1 = (((1 / 2 : ℝ) + q) : ℝ) by ring] at hp
  have hb : (((-3) + (2 * N)) : ℝ) ≤ (0 + 0 + ((-2) + (2 * N))) := by linarith only [hN]
  have he : 0 ≤ beta * ((0 + 0 + ((-2) + (2 * N))) - ((-3) + (2 * N))) + (0 + 0 + 0) - (-1) := by
    have hid : beta * ((0 + 0 + ((-2) + (2 * N))) - ((-3) + (2 * N))) + (0 + 0 + 0) - (-1) = (87 + (4 * ((N-4) ^ 2)) + (38 * (N-4))) / (4 * (N ^ 2)) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have ha : 0 ≤ ((1 / 2 : ℝ) + q) + (beta * ((0 + 0 + ((-2) + (2 * N))) - ((-3) + (2 * N))) + (0 + 0 + 0) - (-1)) - 0 := by
    have hid : ((1 / 2 : ℝ) + q) + (beta * ((0 + 0 + ((-2) + (2 * N))) - ((-3) + (2 * N))) + (0 + 0 + 0) - (-1)) - 0 = (175 + (10 * ((N-4) ^ 2)) + (84 * (N-4))) / (4 * (N ^ 2)) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have hh := monomial_le_common (a := ((1 / 2 : ℝ) + q)) (b := (0 + 0 + ((-2) + (2 * N)))) (d := (0 + 0 + 0))
    (A := 0) (B := ((-3) + (2 * N))) (D := (-1)) (L := 6*N)
    hX hX1 hY hm hmX hK hcurve hb he (by linarith only [ha]) (by linarith only [hN])
  apply hp.trans
  have ht : X ^ (((1 / 2 : ℝ) + q) : ℝ) * Y ^ ((0 + 0 + ((-2) + (2 * N))) : ℝ) * m ^ ((0 + 0 + 0) : ℝ) ≤ (1+K)^(6*N) * (X ^ (3*q+7/2) + Y ^ (2*N-3) * m ^ (-1 : ℝ) + X ^ (q+3/2) * Y ^ (N-2) * m ^ (-1/2 : ℝ)) := by
    apply hh.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simp only [Real.rpow_zero, one_mul]
    have ht0 : 0 ≤ X^(3*q+7/2) := by positivity
    have ht1 : 0 ≤ Y^(2*N-3)*m^(-1:ℝ) := by positivity
    have ht2 : 0 ≤ X^(q+3/2)*Y^(N-2)*m^(-1/2:ℝ) := by positivity
    ring_nf at ht0 ht1 ht2 ⊢
    linarith only [ht0, ht1, ht2]
  
  have H := mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 8)
  convert H using 1
  ring

/-- One integrated monomial of RII-MAIN-GAPS 7.4. -/
theorem scalarThird_integrated_term_11 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    (∫ x in m..X, x ^ (((-5 / 2 : ℝ) + 0 + (3 + (2 * q))) : ℝ) * Y ^ ((0 + ((-1) + (2 * N)) + 0) : ℝ) * m ^ ((0 + 0 + 0) : ℝ)) ≤ 8 * (1+K)^(6*N) * (X ^ (3*q+7/2) + Y ^ (2*N-3) * m ^ (-1 : ℝ) + X ^ (q+3/2) * Y ^ (N-2) * m ^ (-1/2 : ℝ)) := by
  intro q
  let beta := (6*N-1)/(4*N^2)
  have hN0 : N ≠ 0 := by linarith
  have hz : 0 ≤ N-4 := by linarith
  have hq : 7/8 ≤ q := by
    dsimp [q]
    rw [le_div_iff₀ (by positivity : (0:ℝ) < 2*N)]
    linarith only [hN]
  have hp := monomial_integral_upper (a := ((-5 / 2 : ℝ) + 0 + (3 + (2 * q)))) (b := (0 + ((-1) + (2 * N)) + 0)) (d := (0 + 0 + 0))
    hm hmX hY.le (by linarith only [hq])
  rw [show (((-5 / 2 : ℝ) + 0 + (3 + (2 * q))) : ℝ) + 1 = (((3 / 2 : ℝ) + (2 * q)) : ℝ) by ring] at hp
  have hb : (((-3) + (2 * N)) : ℝ) ≤ (0 + ((-1) + (2 * N)) + 0) := by linarith only [hN]
  have he : 0 ≤ beta * ((0 + ((-1) + (2 * N)) + 0) - ((-3) + (2 * N))) + (0 + 0 + 0) - (-1) := by
    have hid : beta * ((0 + ((-1) + (2 * N)) + 0) - ((-3) + (2 * N))) + (0 + 0 + 0) - (-1) = (55 + (2 * ((N-4) ^ 2)) + (22 * (N-4))) / (2 * (N ^ 2)) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have ha : 0 ≤ ((3 / 2 : ℝ) + (2 * q)) + (beta * ((0 + ((-1) + (2 * N)) + 0) - ((-3) + (2 * N))) + (0 + 0 + 0) - (-1)) - 0 := by
    have hid : ((3 / 2 : ℝ) + (2 * q)) + (beta * ((0 + ((-1) + (2 * N)) + 0) - ((-3) + (2 * N))) + (0 + 0 + 0) - (-1)) - 0 = (159 + (9 * ((N-4) ^ 2)) + (76 * (N-4))) / (2 * (N ^ 2)) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have hh := monomial_le_common (a := ((3 / 2 : ℝ) + (2 * q))) (b := (0 + ((-1) + (2 * N)) + 0)) (d := (0 + 0 + 0))
    (A := 0) (B := ((-3) + (2 * N))) (D := (-1)) (L := 6*N)
    hX hX1 hY hm hmX hK hcurve hb he (by linarith only [ha]) (by linarith only [hN])
  apply hp.trans
  have ht : X ^ (((3 / 2 : ℝ) + (2 * q)) : ℝ) * Y ^ ((0 + ((-1) + (2 * N)) + 0) : ℝ) * m ^ ((0 + 0 + 0) : ℝ) ≤ (1+K)^(6*N) * (X ^ (3*q+7/2) + Y ^ (2*N-3) * m ^ (-1 : ℝ) + X ^ (q+3/2) * Y ^ (N-2) * m ^ (-1/2 : ℝ)) := by
    apply hh.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simp only [Real.rpow_zero, one_mul]
    have ht0 : 0 ≤ X^(3*q+7/2) := by positivity
    have ht1 : 0 ≤ Y^(2*N-3)*m^(-1:ℝ) := by positivity
    have ht2 : 0 ≤ X^(q+3/2)*Y^(N-2)*m^(-1/2:ℝ) := by positivity
    ring_nf at ht0 ht1 ht2 ⊢
    linarith only [ht0, ht1, ht2]
  
  have H := mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 8)
  convert H using 1
  ring

/-- One integrated monomial of RII-MAIN-GAPS 7.4. -/
theorem scalarThird_integrated_term_12 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    (∫ x in m..X, x ^ (((-5 / 2 : ℝ) + 0 + (2 + q)) : ℝ) * Y ^ ((0 + ((-1) + (2 * N)) + ((-1) + N)) : ℝ) * m ^ ((0 + 0 + (-1 / 2 : ℝ)) : ℝ)) ≤ 8 * (1+K)^(6*N) * (X ^ (3*q+7/2) + Y ^ (2*N-3) * m ^ (-1 : ℝ) + X ^ (q+3/2) * Y ^ (N-2) * m ^ (-1/2 : ℝ)) := by
  intro q
  let beta := (6*N-1)/(4*N^2)
  have hN0 : N ≠ 0 := by linarith
  have hz : 0 ≤ N-4 := by linarith
  have hq : 7/8 ≤ q := by
    dsimp [q]
    rw [le_div_iff₀ (by positivity : (0:ℝ) < 2*N)]
    linarith only [hN]
  have hp := monomial_integral_upper (a := ((-5 / 2 : ℝ) + 0 + (2 + q))) (b := (0 + ((-1) + (2 * N)) + ((-1) + N))) (d := (0 + 0 + (-1 / 2 : ℝ)))
    hm hmX hY.le (by linarith only [hq])
  rw [show (((-5 / 2 : ℝ) + 0 + (2 + q)) : ℝ) + 1 = (((1 / 2 : ℝ) + q) : ℝ) by ring] at hp
  have hb : (((-3) + (2 * N)) : ℝ) ≤ (0 + ((-1) + (2 * N)) + ((-1) + N)) := by linarith only [hN]
  have he : 0 ≤ beta * ((0 + ((-1) + (2 * N)) + ((-1) + N)) - ((-3) + (2 * N))) + (0 + 0 + (-1 / 2 : ℝ)) - (-1) := by
    have hid : beta * ((0 + ((-1) + (2 * N)) + ((-1) + N)) - ((-3) + (2 * N))) + (0 + 0 + (-1 / 2 : ℝ)) - (-1) = (147 + (8 * ((N-4) ^ 2)) + (69 * (N-4))) / (4 * (N ^ 2)) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have ha : 0 ≤ ((1 / 2 : ℝ) + q) + (beta * ((0 + ((-1) + (2 * N)) + ((-1) + N)) - ((-3) + (2 * N))) + (0 + 0 + (-1 / 2 : ℝ)) - (-1)) - 0 := by
    have hid : ((1 / 2 : ℝ) + q) + (beta * ((0 + ((-1) + (2 * N)) + ((-1) + N)) - ((-3) + (2 * N))) + (0 + 0 + (-1 / 2 : ℝ)) - (-1)) - 0 = (235 + (14 * ((N-4) ^ 2)) + (115 * (N-4))) / (4 * (N ^ 2)) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have hh := monomial_le_common (a := ((1 / 2 : ℝ) + q)) (b := (0 + ((-1) + (2 * N)) + ((-1) + N))) (d := (0 + 0 + (-1 / 2 : ℝ)))
    (A := 0) (B := ((-3) + (2 * N))) (D := (-1)) (L := 6*N)
    hX hX1 hY hm hmX hK hcurve hb he (by linarith only [ha]) (by linarith only [hN])
  apply hp.trans
  have ht : X ^ (((1 / 2 : ℝ) + q) : ℝ) * Y ^ ((0 + ((-1) + (2 * N)) + ((-1) + N)) : ℝ) * m ^ ((0 + 0 + (-1 / 2 : ℝ)) : ℝ) ≤ (1+K)^(6*N) * (X ^ (3*q+7/2) + Y ^ (2*N-3) * m ^ (-1 : ℝ) + X ^ (q+3/2) * Y ^ (N-2) * m ^ (-1/2 : ℝ)) := by
    apply hh.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simp only [Real.rpow_zero, one_mul]
    have ht0 : 0 ≤ X^(3*q+7/2) := by positivity
    have ht1 : 0 ≤ Y^(2*N-3)*m^(-1:ℝ) := by positivity
    have ht2 : 0 ≤ X^(q+3/2)*Y^(N-2)*m^(-1/2:ℝ) := by positivity
    ring_nf at ht0 ht1 ht2 ⊢
    linarith only [ht0, ht1, ht2]
  
  have H := mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 8)
  convert H using 1
  ring

/-- One integrated monomial of RII-MAIN-GAPS 7.4. -/
theorem scalarThird_integrated_term_13 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    (∫ x in m..X, x ^ (((-5 / 2 : ℝ) + 0 + 0) : ℝ) * Y ^ ((0 + ((-1) + (2 * N)) + ((-2) + (2 * N))) : ℝ) * m ^ ((0 + 0 + 0) : ℝ)) ≤ 8 * (1+K)^(6*N) * (X ^ (3*q+7/2) + Y ^ (2*N-3) * m ^ (-1 : ℝ) + X ^ (q+3/2) * Y ^ (N-2) * m ^ (-1/2 : ℝ)) := by
  intro q
  let beta := (6*N-1)/(4*N^2)
  have hN0 : N ≠ 0 := by linarith
  have hz : 0 ≤ N-4 := by linarith
  have hq : 7/8 ≤ q := by
    dsimp [q]
    rw [le_div_iff₀ (by positivity : (0:ℝ) < 2*N)]
    linarith only [hN]
  have hp := monomial_integral_lower (a := ((-5 / 2 : ℝ) + 0 + 0)) (b := (0 + ((-1) + (2 * N)) + ((-2) + (2 * N)))) (d := (0 + 0 + 0))
    hm hmX hY.le (by norm_num)
  rw [show (((-5 / 2 : ℝ) + 0 + 0) : ℝ) + 1 + (0 + 0 + 0) = ((-3 / 2 : ℝ) : ℝ) by ring] at hp
  have hb : (((-3) + (2 * N)) : ℝ) ≤ (0 + ((-1) + (2 * N)) + ((-2) + (2 * N))) := by linarith only [hN]
  have he : 0 ≤ beta * ((0 + ((-1) + (2 * N)) + ((-2) + (2 * N))) - ((-3) + (2 * N))) + (-3 / 2 : ℝ) - (-1) := by
    have hid : beta * ((0 + ((-1) + (2 * N)) + ((-2) + (2 * N))) - ((-3) + (2 * N))) + (-3 / 2 : ℝ) - (-1) = (19 + (5 * (N-4))) / (2 * N) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have ha : 0 ≤ 0 + (beta * ((0 + ((-1) + (2 * N)) + ((-2) + (2 * N))) - ((-3) + (2 * N))) + (-3 / 2 : ℝ) - (-1)) - 0 := by
    have hid : 0 + (beta * ((0 + ((-1) + (2 * N)) + ((-2) + (2 * N))) - ((-3) + (2 * N))) + (-3 / 2 : ℝ) - (-1)) - 0 = (19 + (5 * (N-4))) / (2 * N) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have hh := monomial_le_common (a := 0) (b := (0 + ((-1) + (2 * N)) + ((-2) + (2 * N)))) (d := (-3 / 2 : ℝ))
    (A := 0) (B := ((-3) + (2 * N))) (D := (-1)) (L := 6*N)
    hX hX1 hY hm hmX hK hcurve hb he (by linarith only [ha]) (by linarith only [hN])
  apply hp.trans
  have ht : X ^ (0 : ℝ) * Y ^ ((0 + ((-1) + (2 * N)) + ((-2) + (2 * N))) : ℝ) * m ^ ((-3 / 2 : ℝ) : ℝ) ≤ (1+K)^(6*N) * (X ^ (3*q+7/2) + Y ^ (2*N-3) * m ^ (-1 : ℝ) + X ^ (q+3/2) * Y ^ (N-2) * m ^ (-1/2 : ℝ)) := by
    apply hh.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simp only [Real.rpow_zero, one_mul]
    have ht0 : 0 ≤ X^(3*q+7/2) := by positivity
    have ht1 : 0 ≤ Y^(2*N-3)*m^(-1:ℝ) := by positivity
    have ht2 : 0 ≤ X^(q+3/2)*Y^(N-2)*m^(-1/2:ℝ) := by positivity
    ring_nf at ht0 ht1 ht2 ⊢
    linarith only [ht0, ht1, ht2]
  simp only [Real.rpow_zero, one_mul] at ht
  have H := mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 8)
  convert H using 1
  ring

/-- One integrated monomial of RII-MAIN-GAPS 7.4. -/
theorem scalarThird_integrated_term_14 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    (∫ x in m..X, x ^ (((-3 / 2 : ℝ) + (2 + q) + (2 + q) + q) : ℝ) * Y ^ ((0 + 0 + 0 + 0) : ℝ) * m ^ ((0 + 0 + 0 + 0) : ℝ)) ≤ 8 * (1+K)^(6*N) * (X ^ (3*q+7/2) + Y ^ (2*N-3) * m ^ (-1 : ℝ) + X ^ (q+3/2) * Y ^ (N-2) * m ^ (-1/2 : ℝ)) := by
  intro q
  let beta := (6*N-1)/(4*N^2)
  have hN0 : N ≠ 0 := by linarith
  have hz : 0 ≤ N-4 := by linarith
  have hq : 7/8 ≤ q := by
    dsimp [q]
    rw [le_div_iff₀ (by positivity : (0:ℝ) < 2*N)]
    linarith only [hN]
  have hp := monomial_integral_upper (a := ((-3 / 2 : ℝ) + (2 + q) + (2 + q) + q)) (b := (0 + 0 + 0 + 0)) (d := (0 + 0 + 0 + 0))
    hm hmX hY.le (by linarith only [hq])
  rw [show (((-3 / 2 : ℝ) + (2 + q) + (2 + q) + q) : ℝ) + 1 = (((7 / 2 : ℝ) + (3 * q)) : ℝ) by ring] at hp
  have hb : (0 : ℝ) ≤ (0 + 0 + 0 + 0) := by linarith only [hN]
  have he : 0 ≤ beta * ((0 + 0 + 0 + 0) - 0) + (0 + 0 + 0 + 0) - 0 := by
    have hid : beta * ((0 + 0 + 0 + 0) - 0) + (0 + 0 + 0 + 0) - 0 = 0 / 1 := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have ha : 0 ≤ ((7 / 2 : ℝ) + (3 * q)) + (beta * ((0 + 0 + 0 + 0) - 0) + (0 + 0 + 0 + 0) - 0) - ((7 / 2 : ℝ) + (3 * q)) := by
    have hid : ((7 / 2 : ℝ) + (3 * q)) + (beta * ((0 + 0 + 0 + 0) - 0) + (0 + 0 + 0 + 0) - 0) - ((7 / 2 : ℝ) + (3 * q)) = 0 / 1 := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have hh := monomial_le_common (a := ((7 / 2 : ℝ) + (3 * q))) (b := (0 + 0 + 0 + 0)) (d := (0 + 0 + 0 + 0))
    (A := ((7 / 2 : ℝ) + (3 * q))) (B := 0) (D := 0) (L := 6*N)
    hX hX1 hY hm hmX hK hcurve hb he (by linarith only [ha]) (by linarith only [hN])
  apply hp.trans
  have ht : X ^ (((7 / 2 : ℝ) + (3 * q)) : ℝ) * Y ^ ((0 + 0 + 0 + 0) : ℝ) * m ^ ((0 + 0 + 0 + 0) : ℝ) ≤ (1+K)^(6*N) * (X ^ (3*q+7/2) + Y ^ (2*N-3) * m ^ (-1 : ℝ) + X ^ (q+3/2) * Y ^ (N-2) * m ^ (-1/2 : ℝ)) := by
    apply hh.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simp only [Real.rpow_zero, mul_one]
    have ht0 : 0 ≤ X^(3*q+7/2) := by positivity
    have ht1 : 0 ≤ Y^(2*N-3)*m^(-1:ℝ) := by positivity
    have ht2 : 0 ≤ X^(q+3/2)*Y^(N-2)*m^(-1/2:ℝ) := by positivity
    ring_nf at ht0 ht1 ht2 ⊢
    linarith only [ht0, ht1, ht2]
  
  have H := mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 8)
  convert H using 1
  ring

/-- One integrated monomial of RII-MAIN-GAPS 7.4. -/
theorem scalarThird_integrated_term_15 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    (∫ x in m..X, x ^ (((-3 / 2 : ℝ) + (2 + q) + (2 + q) + (-3 / 2 : ℝ)) : ℝ) * Y ^ ((0 + 0 + 0 + ((-1) + N)) : ℝ) * m ^ ((0 + 0 + 0 + 0) : ℝ)) ≤ 8 * (1+K)^(6*N) * (X ^ (3*q+7/2) + Y ^ (2*N-3) * m ^ (-1 : ℝ) + X ^ (q+3/2) * Y ^ (N-2) * m ^ (-1/2 : ℝ)) := by
  intro q
  let beta := (6*N-1)/(4*N^2)
  have hN0 : N ≠ 0 := by linarith
  have hz : 0 ≤ N-4 := by linarith
  have hq : 7/8 ≤ q := by
    dsimp [q]
    rw [le_div_iff₀ (by positivity : (0:ℝ) < 2*N)]
    linarith only [hN]
  have hp := monomial_integral_upper (a := ((-3 / 2 : ℝ) + (2 + q) + (2 + q) + (-3 / 2 : ℝ))) (b := (0 + 0 + 0 + ((-1) + N))) (d := (0 + 0 + 0 + 0))
    hm hmX hY.le (by linarith only [hq])
  rw [show (((-3 / 2 : ℝ) + (2 + q) + (2 + q) + (-3 / 2 : ℝ)) : ℝ) + 1 = ((2 + (2 * q)) : ℝ) by ring] at hp
  have hb : (((-2) + N) : ℝ) ≤ (0 + 0 + 0 + ((-1) + N)) := by linarith only [hN]
  have he : 0 ≤ beta * ((0 + 0 + 0 + ((-1) + N)) - ((-2) + N)) + (0 + 0 + 0 + 0) - (-1 / 2 : ℝ) := by
    have hid : beta * ((0 + 0 + 0 + ((-1) + N)) - ((-2) + N)) + (0 + 0 + 0 + 0) - (-1 / 2 : ℝ) = (55 + (2 * ((N-4) ^ 2)) + (22 * (N-4))) / (4 * (N ^ 2)) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have ha : 0 ≤ (2 + (2 * q)) + (beta * ((0 + 0 + 0 + ((-1) + N)) - ((-2) + N)) + (0 + 0 + 0 + 0) - (-1 / 2 : ℝ)) - ((3 / 2 : ℝ) + q) := by
    have hid : (2 + (2 * q)) + (beta * ((0 + 0 + 0 + ((-1) + N)) - ((-2) + N)) + (0 + 0 + 0 + 0) - (-1 / 2 : ℝ)) - ((3 / 2 : ℝ) + q) = (143 + (8 * ((N-4) ^ 2)) + (68 * (N-4))) / (4 * (N ^ 2)) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have hh := monomial_le_common (a := (2 + (2 * q))) (b := (0 + 0 + 0 + ((-1) + N))) (d := (0 + 0 + 0 + 0))
    (A := ((3 / 2 : ℝ) + q)) (B := ((-2) + N)) (D := (-1 / 2 : ℝ)) (L := 6*N)
    hX hX1 hY hm hmX hK hcurve hb he (by linarith only [ha]) (by linarith only [hN])
  apply hp.trans
  have ht : X ^ ((2 + (2 * q)) : ℝ) * Y ^ ((0 + 0 + 0 + ((-1) + N)) : ℝ) * m ^ ((0 + 0 + 0 + 0) : ℝ) ≤ (1+K)^(6*N) * (X ^ (3*q+7/2) + Y ^ (2*N-3) * m ^ (-1 : ℝ) + X ^ (q+3/2) * Y ^ (N-2) * m ^ (-1/2 : ℝ)) := by
    apply hh.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    
    have ht0 : 0 ≤ X^(3*q+7/2) := by positivity
    have ht1 : 0 ≤ Y^(2*N-3)*m^(-1:ℝ) := by positivity
    have ht2 : 0 ≤ X^(q+3/2)*Y^(N-2)*m^(-1/2:ℝ) := by positivity
    ring_nf at ht0 ht1 ht2 ⊢
    linarith only [ht0, ht1, ht2]
  
  have H := mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 8)
  convert H using 1
  ring

/-- One integrated monomial of RII-MAIN-GAPS 7.4. -/
theorem scalarThird_integrated_term_16 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    (∫ x in m..X, x ^ (((-3 / 2 : ℝ) + (2 + q) + 0 + q) : ℝ) * Y ^ ((0 + 0 + ((-1) + (2 * N)) + 0) : ℝ) * m ^ ((0 + 0 + 0 + 0) : ℝ)) ≤ 8 * (1+K)^(6*N) * (X ^ (3*q+7/2) + Y ^ (2*N-3) * m ^ (-1 : ℝ) + X ^ (q+3/2) * Y ^ (N-2) * m ^ (-1/2 : ℝ)) := by
  intro q
  let beta := (6*N-1)/(4*N^2)
  have hN0 : N ≠ 0 := by linarith
  have hz : 0 ≤ N-4 := by linarith
  have hq : 7/8 ≤ q := by
    dsimp [q]
    rw [le_div_iff₀ (by positivity : (0:ℝ) < 2*N)]
    linarith only [hN]
  have hp := monomial_integral_upper (a := ((-3 / 2 : ℝ) + (2 + q) + 0 + q)) (b := (0 + 0 + ((-1) + (2 * N)) + 0)) (d := (0 + 0 + 0 + 0))
    hm hmX hY.le (by linarith only [hq])
  rw [show (((-3 / 2 : ℝ) + (2 + q) + 0 + q) : ℝ) + 1 = (((3 / 2 : ℝ) + (2 * q)) : ℝ) by ring] at hp
  have hb : (((-3) + (2 * N)) : ℝ) ≤ (0 + 0 + ((-1) + (2 * N)) + 0) := by linarith only [hN]
  have he : 0 ≤ beta * ((0 + 0 + ((-1) + (2 * N)) + 0) - ((-3) + (2 * N))) + (0 + 0 + 0 + 0) - (-1) := by
    have hid : beta * ((0 + 0 + ((-1) + (2 * N)) + 0) - ((-3) + (2 * N))) + (0 + 0 + 0 + 0) - (-1) = (55 + (2 * ((N-4) ^ 2)) + (22 * (N-4))) / (2 * (N ^ 2)) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have ha : 0 ≤ ((3 / 2 : ℝ) + (2 * q)) + (beta * ((0 + 0 + ((-1) + (2 * N)) + 0) - ((-3) + (2 * N))) + (0 + 0 + 0 + 0) - (-1)) - 0 := by
    have hid : ((3 / 2 : ℝ) + (2 * q)) + (beta * ((0 + 0 + ((-1) + (2 * N)) + 0) - ((-3) + (2 * N))) + (0 + 0 + 0 + 0) - (-1)) - 0 = (159 + (9 * ((N-4) ^ 2)) + (76 * (N-4))) / (2 * (N ^ 2)) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have hh := monomial_le_common (a := ((3 / 2 : ℝ) + (2 * q))) (b := (0 + 0 + ((-1) + (2 * N)) + 0)) (d := (0 + 0 + 0 + 0))
    (A := 0) (B := ((-3) + (2 * N))) (D := (-1)) (L := 6*N)
    hX hX1 hY hm hmX hK hcurve hb he (by linarith only [ha]) (by linarith only [hN])
  apply hp.trans
  have ht : X ^ (((3 / 2 : ℝ) + (2 * q)) : ℝ) * Y ^ ((0 + 0 + ((-1) + (2 * N)) + 0) : ℝ) * m ^ ((0 + 0 + 0 + 0) : ℝ) ≤ (1+K)^(6*N) * (X ^ (3*q+7/2) + Y ^ (2*N-3) * m ^ (-1 : ℝ) + X ^ (q+3/2) * Y ^ (N-2) * m ^ (-1/2 : ℝ)) := by
    apply hh.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simp only [Real.rpow_zero, one_mul]
    have ht0 : 0 ≤ X^(3*q+7/2) := by positivity
    have ht1 : 0 ≤ Y^(2*N-3)*m^(-1:ℝ) := by positivity
    have ht2 : 0 ≤ X^(q+3/2)*Y^(N-2)*m^(-1/2:ℝ) := by positivity
    ring_nf at ht0 ht1 ht2 ⊢
    linarith only [ht0, ht1, ht2]
  
  have H := mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 8)
  convert H using 1
  ring

/-- One integrated monomial of RII-MAIN-GAPS 7.4. -/
theorem scalarThird_integrated_term_17 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    (∫ x in m..X, x ^ (((-3 / 2 : ℝ) + (2 + q) + 0 + (-3 / 2 : ℝ)) : ℝ) * Y ^ ((0 + 0 + ((-1) + (2 * N)) + ((-1) + N)) : ℝ) * m ^ ((0 + 0 + 0 + 0) : ℝ)) ≤ 8 * (1+K)^(6*N) * (X ^ (3*q+7/2) + Y ^ (2*N-3) * m ^ (-1 : ℝ) + X ^ (q+3/2) * Y ^ (N-2) * m ^ (-1/2 : ℝ)) := by
  intro q
  let beta := (6*N-1)/(4*N^2)
  have hN0 : N ≠ 0 := by linarith
  have hz : 0 ≤ N-4 := by linarith
  have hq : 7/8 ≤ q := by
    dsimp [q]
    rw [le_div_iff₀ (by positivity : (0:ℝ) < 2*N)]
    linarith only [hN]
  have hp := monomial_integral_upper (a := ((-3 / 2 : ℝ) + (2 + q) + 0 + (-3 / 2 : ℝ))) (b := (0 + 0 + ((-1) + (2 * N)) + ((-1) + N))) (d := (0 + 0 + 0 + 0))
    hm hmX hY.le (by linarith only [hq])
  rw [show (((-3 / 2 : ℝ) + (2 + q) + 0 + (-3 / 2 : ℝ)) : ℝ) + 1 = (q : ℝ) by ring] at hp
  have hb : (((-3) + (2 * N)) : ℝ) ≤ (0 + 0 + ((-1) + (2 * N)) + ((-1) + N)) := by linarith only [hN]
  have he : 0 ≤ beta * ((0 + 0 + ((-1) + (2 * N)) + ((-1) + N)) - ((-3) + (2 * N))) + (0 + 0 + 0 + 0) - (-1) := by
    have hid : beta * ((0 + 0 + ((-1) + (2 * N)) + ((-1) + N)) - ((-3) + (2 * N))) + (0 + 0 + 0 + 0) - (-1) = (179 + (10 * ((N-4) ^ 2)) + (85 * (N-4))) / (4 * (N ^ 2)) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have ha : 0 ≤ q + (beta * ((0 + 0 + ((-1) + (2 * N)) + ((-1) + N)) - ((-3) + (2 * N))) + (0 + 0 + 0 + 0) - (-1)) - 0 := by
    have hid : q + (beta * ((0 + 0 + ((-1) + (2 * N)) + ((-1) + N)) - ((-3) + (2 * N))) + (0 + 0 + 0 + 0) - (-1)) - 0 = (235 + (14 * ((N-4) ^ 2)) + (115 * (N-4))) / (4 * (N ^ 2)) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have hh := monomial_le_common (a := q) (b := (0 + 0 + ((-1) + (2 * N)) + ((-1) + N))) (d := (0 + 0 + 0 + 0))
    (A := 0) (B := ((-3) + (2 * N))) (D := (-1)) (L := 6*N)
    hX hX1 hY hm hmX hK hcurve hb he (by linarith only [ha]) (by linarith only [hN])
  apply hp.trans
  have ht : X ^ (q : ℝ) * Y ^ ((0 + 0 + ((-1) + (2 * N)) + ((-1) + N)) : ℝ) * m ^ ((0 + 0 + 0 + 0) : ℝ) ≤ (1+K)^(6*N) * (X ^ (3*q+7/2) + Y ^ (2*N-3) * m ^ (-1 : ℝ) + X ^ (q+3/2) * Y ^ (N-2) * m ^ (-1/2 : ℝ)) := by
    apply hh.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simp only [Real.rpow_zero, one_mul]
    have ht0 : 0 ≤ X^(3*q+7/2) := by positivity
    have ht1 : 0 ≤ Y^(2*N-3)*m^(-1:ℝ) := by positivity
    have ht2 : 0 ≤ X^(q+3/2)*Y^(N-2)*m^(-1/2:ℝ) := by positivity
    ring_nf at ht0 ht1 ht2 ⊢
    linarith only [ht0, ht1, ht2]
  
  have H := mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 8)
  convert H using 1
  ring

end CriticalCollapse.RiiOwnerC
