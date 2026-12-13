module

public import CriticalCollapse.Proofs.RiiOwnerC.MonomialComparison

@[expose] public section

namespace CriticalCollapse.RiiOwnerC

/-- One explicit monomial certificate for arXiv v1 L.1833. -/
private theorem radiusThird_term_0 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    X ^ ((2 + (2 * q)) + (2 + q) : ℝ) * Y ^ (0 + 0 : ℝ) * m ^ (0 + 0 : ℝ) ≤ (1+K) ^ (4*N) * (X ^ (3*q+4) + X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) + Y ^ (2*N-3)) := by
  intro q
  let beta := (6 * N - 1) / (4 * N ^ 2)
  let T := X ^ (3*q+4) + X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) + Y ^ (2*N-3)
  let W := (1+K) ^ (4*N) * T
  have hN0 : N ≠ 0 := by linarith
  have hz : 0 ≤ N - 4 := by linarith
  have ht0 : 0 ≤ X ^ (3*q+4) := by positivity
  have ht1 : 0 ≤ X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) := by positivity
  have ht2 : 0 ≤ Y ^ (2*N-3) := by positivity
  have hb : (0 : ℝ) ≤ (0 + 0 : ℝ) := by linarith only [hN]
  have he : 0 ≤ beta * ((0 + 0 : ℝ) - 0) + (0 + 0 : ℝ) - 0 := by
    have hid : beta * ((0 + 0 : ℝ) - 0) + (0 + 0 : ℝ) - 0 = 0 / 1 := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have ha : 0 ≤ ((2 + (2 * q)) + (2 + q) : ℝ) + (beta * ((0 + 0 : ℝ) - 0) + (0 + 0 : ℝ) - 0) - (4 + (3 * q)) := by
    have hid : ((2 + (2 * q)) + (2 + q) : ℝ) + (beta * ((0 + 0 : ℝ) - 0) + (0 + 0 : ℝ) - 0) - (4 + (3 * q)) = 0 / 1 := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have hh := monomial_le_common (a := ((2 + (2 * q)) + (2 + q) : ℝ)) (b := (0 + 0 : ℝ)) (d := (0 + 0 : ℝ))
    (A := (4 + (3 * q))) (B := 0) (D := 0) (L := 4*N)
    hX hX1 hY hm hmX hK hcurve hb he (by linarith only [ha])
    (by linarith only [hN])
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [Real.rpow_zero, mul_one]
  ring_nf at ht0 ht1 ht2 ⊢
  linarith only [ht0, ht1, ht2]

/-- One explicit monomial certificate for arXiv v1 L.1833. -/
private theorem radiusThird_term_1 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    X ^ ((2 + (2 * q)) + 0 : ℝ) * Y ^ (0 + ((-1) + (2 * N)) : ℝ) * m ^ (0 + 0 : ℝ) ≤ (1+K) ^ (4*N) * (X ^ (3*q+4) + X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) + Y ^ (2*N-3)) := by
  intro q
  let beta := (6 * N - 1) / (4 * N ^ 2)
  let T := X ^ (3*q+4) + X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) + Y ^ (2*N-3)
  let W := (1+K) ^ (4*N) * T
  have hN0 : N ≠ 0 := by linarith
  have hz : 0 ≤ N - 4 := by linarith
  have ht0 : 0 ≤ X ^ (3*q+4) := by positivity
  have ht1 : 0 ≤ X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) := by positivity
  have ht2 : 0 ≤ Y ^ (2*N-3) := by positivity
  have hb : (((-2) + N) : ℝ) ≤ (0 + ((-1) + (2 * N)) : ℝ) := by linarith only [hN]
  have he : 0 ≤ beta * ((0 + ((-1) + (2 * N)) : ℝ) - ((-2) + N)) + (0 + 0 : ℝ) - (-1 / 2 : ℝ) := by
    have hid : beta * ((0 + ((-1) + (2 * N)) : ℝ) - ((-2) + N)) + (0 + 0 : ℝ) - (-1 / 2 : ℝ) = (147 + (8 * ((N - 4) ^ 2)) + (69 * (N - 4))) / (4 * (N ^ 2)) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have ha : 0 ≤ ((2 + (2 * q)) + 0 : ℝ) + (beta * ((0 + ((-1) + (2 * N)) : ℝ) - ((-2) + N)) + (0 + 0 : ℝ) - (-1 / 2 : ℝ)) - (2 + q) := by
    have hid : ((2 + (2 * q)) + 0 : ℝ) + (beta * ((0 + ((-1) + (2 * N)) : ℝ) - ((-2) + N)) + (0 + 0 : ℝ) - (-1 / 2 : ℝ)) - (2 + q) = (203 + (12 * ((N - 4) ^ 2)) + (99 * (N - 4))) / (4 * (N ^ 2)) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have hh := monomial_le_common (a := ((2 + (2 * q)) + 0 : ℝ)) (b := (0 + ((-1) + (2 * N)) : ℝ)) (d := (0 + 0 : ℝ))
    (A := (2 + q)) (B := ((-2) + N)) (D := (-1 / 2 : ℝ)) (L := 4*N)
    hX hX1 hY hm hmX hK hcurve hb he (by linarith only [ha])
    (by linarith only [hN])
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  ring_nf at ht0 ht1 ht2 ⊢
  linarith only [ht0, ht1, ht2]

/-- One explicit monomial certificate for arXiv v1 L.1833. -/
private theorem radiusThird_term_2 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    X ^ (0 + (2 + q) : ℝ) * Y ^ (((-2) + N) + 0 : ℝ) * m ^ ((-1 / 2 : ℝ) + 0 : ℝ) ≤ (1+K) ^ (4*N) * (X ^ (3*q+4) + X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) + Y ^ (2*N-3)) := by
  intro q
  let beta := (6 * N - 1) / (4 * N ^ 2)
  let T := X ^ (3*q+4) + X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) + Y ^ (2*N-3)
  let W := (1+K) ^ (4*N) * T
  have hN0 : N ≠ 0 := by linarith
  have hz : 0 ≤ N - 4 := by linarith
  have ht0 : 0 ≤ X ^ (3*q+4) := by positivity
  have ht1 : 0 ≤ X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) := by positivity
  have ht2 : 0 ≤ Y ^ (2*N-3) := by positivity
  have hb : (((-2) + N) : ℝ) ≤ (((-2) + N) + 0 : ℝ) := by linarith only [hN]
  have he : 0 ≤ beta * ((((-2) + N) + 0 : ℝ) - ((-2) + N)) + ((-1 / 2 : ℝ) + 0 : ℝ) - (-1 / 2 : ℝ) := by
    have hid : beta * ((((-2) + N) + 0 : ℝ) - ((-2) + N)) + ((-1 / 2 : ℝ) + 0 : ℝ) - (-1 / 2 : ℝ) = 0 / 1 := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have ha : 0 ≤ (0 + (2 + q) : ℝ) + (beta * ((((-2) + N) + 0 : ℝ) - ((-2) + N)) + ((-1 / 2 : ℝ) + 0 : ℝ) - (-1 / 2 : ℝ)) - (2 + q) := by
    have hid : (0 + (2 + q) : ℝ) + (beta * ((((-2) + N) + 0 : ℝ) - ((-2) + N)) + ((-1 / 2 : ℝ) + 0 : ℝ) - (-1 / 2 : ℝ)) - (2 + q) = 0 / 1 := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have hh := monomial_le_common (a := (0 + (2 + q) : ℝ)) (b := (((-2) + N) + 0 : ℝ)) (d := ((-1 / 2 : ℝ) + 0 : ℝ))
    (A := (2 + q)) (B := ((-2) + N)) (D := (-1 / 2 : ℝ)) (L := 4*N)
    hX hX1 hY hm hmX hK hcurve hb he (by linarith only [ha])
    (by linarith only [hN])
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  ring_nf at ht0 ht1 ht2 ⊢
  linarith only [ht0, ht1, ht2]

/-- One explicit monomial certificate for arXiv v1 L.1833. -/
private theorem radiusThird_term_3 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    X ^ (0 + 0 : ℝ) * Y ^ (((-2) + N) + ((-1) + (2 * N)) : ℝ) * m ^ ((-1 / 2 : ℝ) + 0 : ℝ) ≤ (1+K) ^ (4*N) * (X ^ (3*q+4) + X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) + Y ^ (2*N-3)) := by
  intro q
  let beta := (6 * N - 1) / (4 * N ^ 2)
  let T := X ^ (3*q+4) + X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) + Y ^ (2*N-3)
  let W := (1+K) ^ (4*N) * T
  have hN0 : N ≠ 0 := by linarith
  have hz : 0 ≤ N - 4 := by linarith
  have ht0 : 0 ≤ X ^ (3*q+4) := by positivity
  have ht1 : 0 ≤ X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) := by positivity
  have ht2 : 0 ≤ Y ^ (2*N-3) := by positivity
  have hb : (((-3) + (2 * N)) : ℝ) ≤ (((-2) + N) + ((-1) + (2 * N)) : ℝ) := by linarith only [hN]
  have he : 0 ≤ beta * ((((-2) + N) + ((-1) + (2 * N)) : ℝ) - ((-3) + (2 * N))) + ((-1 / 2 : ℝ) + 0 : ℝ) - 0 := by
    have hid : beta * ((((-2) + N) + ((-1) + (2 * N)) : ℝ) - ((-3) + (2 * N))) + ((-1 / 2 : ℝ) + 0 : ℝ) - 0 = (15 + (4 * (N - 4))) / (4 * N) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have ha : 0 ≤ (0 + 0 : ℝ) + (beta * ((((-2) + N) + ((-1) + (2 * N)) : ℝ) - ((-3) + (2 * N))) + ((-1 / 2 : ℝ) + 0 : ℝ) - 0) - 0 := by
    have hid : (0 + 0 : ℝ) + (beta * ((((-2) + N) + ((-1) + (2 * N)) : ℝ) - ((-3) + (2 * N))) + ((-1 / 2 : ℝ) + 0 : ℝ) - 0) - 0 = (15 + (4 * (N - 4))) / (4 * N) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have hh := monomial_le_common (a := (0 + 0 : ℝ)) (b := (((-2) + N) + ((-1) + (2 * N)) : ℝ)) (d := ((-1 / 2 : ℝ) + 0 : ℝ))
    (A := 0) (B := ((-3) + (2 * N))) (D := 0) (L := 4*N)
    hX hX1 hY hm hmX hK hcurve hb he (by linarith only [ha])
    (by linarith only [hN])
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [Real.rpow_zero, one_mul, mul_one]
  ring_nf at ht0 ht1 ht2 ⊢
  linarith only [ht0, ht1, ht2]

/-- One explicit monomial certificate for arXiv v1 L.1833. -/
private theorem radiusThird_term_4 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    X ^ ((1 + q) + (3 + (2 * q)) : ℝ) * Y ^ (0 + 0 : ℝ) * m ^ (0 + 0 : ℝ) ≤ (1+K) ^ (4*N) * (X ^ (3*q+4) + X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) + Y ^ (2*N-3)) := by
  intro q
  let beta := (6 * N - 1) / (4 * N ^ 2)
  let T := X ^ (3*q+4) + X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) + Y ^ (2*N-3)
  let W := (1+K) ^ (4*N) * T
  have hN0 : N ≠ 0 := by linarith
  have hz : 0 ≤ N - 4 := by linarith
  have ht0 : 0 ≤ X ^ (3*q+4) := by positivity
  have ht1 : 0 ≤ X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) := by positivity
  have ht2 : 0 ≤ Y ^ (2*N-3) := by positivity
  have hb : (0 : ℝ) ≤ (0 + 0 : ℝ) := by linarith only [hN]
  have he : 0 ≤ beta * ((0 + 0 : ℝ) - 0) + (0 + 0 : ℝ) - 0 := by
    have hid : beta * ((0 + 0 : ℝ) - 0) + (0 + 0 : ℝ) - 0 = 0 / 1 := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have ha : 0 ≤ ((1 + q) + (3 + (2 * q)) : ℝ) + (beta * ((0 + 0 : ℝ) - 0) + (0 + 0 : ℝ) - 0) - (4 + (3 * q)) := by
    have hid : ((1 + q) + (3 + (2 * q)) : ℝ) + (beta * ((0 + 0 : ℝ) - 0) + (0 + 0 : ℝ) - 0) - (4 + (3 * q)) = 0 / 1 := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have hh := monomial_le_common (a := ((1 + q) + (3 + (2 * q)) : ℝ)) (b := (0 + 0 : ℝ)) (d := (0 + 0 : ℝ))
    (A := (4 + (3 * q))) (B := 0) (D := 0) (L := 4*N)
    hX hX1 hY hm hmX hK hcurve hb he (by linarith only [ha])
    (by linarith only [hN])
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [Real.rpow_zero, mul_one]
  ring_nf at ht0 ht1 ht2 ⊢
  linarith only [ht0, ht1, ht2]

/-- One explicit monomial certificate for arXiv v1 L.1833. -/
private theorem radiusThird_term_5 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    X ^ ((1 + q) + (2 + q) : ℝ) * Y ^ (0 + ((-1) + N) : ℝ) * m ^ (0 + (-1 / 2 : ℝ) : ℝ) ≤ (1+K) ^ (4*N) * (X ^ (3*q+4) + X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) + Y ^ (2*N-3)) := by
  intro q
  let beta := (6 * N - 1) / (4 * N ^ 2)
  let T := X ^ (3*q+4) + X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) + Y ^ (2*N-3)
  let W := (1+K) ^ (4*N) * T
  have hN0 : N ≠ 0 := by linarith
  have hz : 0 ≤ N - 4 := by linarith
  have ht0 : 0 ≤ X ^ (3*q+4) := by positivity
  have ht1 : 0 ≤ X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) := by positivity
  have ht2 : 0 ≤ Y ^ (2*N-3) := by positivity
  have hb : (((-2) + N) : ℝ) ≤ (0 + ((-1) + N) : ℝ) := by linarith only [hN]
  have he : 0 ≤ beta * ((0 + ((-1) + N) : ℝ) - ((-2) + N)) + (0 + (-1 / 2 : ℝ) : ℝ) - (-1 / 2 : ℝ) := by
    have hid : beta * ((0 + ((-1) + N) : ℝ) - ((-2) + N)) + (0 + (-1 / 2 : ℝ) : ℝ) - (-1 / 2 : ℝ) = (23 + (6 * (N - 4))) / (4 * (N ^ 2)) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have ha : 0 ≤ ((1 + q) + (2 + q) : ℝ) + (beta * ((0 + ((-1) + N) : ℝ) - ((-2) + N)) + (0 + (-1 / 2 : ℝ) : ℝ) - (-1 / 2 : ℝ)) - (2 + q) := by
    have hid : ((1 + q) + (2 + q) : ℝ) + (beta * ((0 + ((-1) + N) : ℝ) - ((-2) + N)) + (0 + (-1 / 2 : ℝ) : ℝ) - (-1 / 2 : ℝ)) - (2 + q) = (143 + (8 * ((N - 4) ^ 2)) + (68 * (N - 4))) / (4 * (N ^ 2)) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have hh := monomial_le_common (a := ((1 + q) + (2 + q) : ℝ)) (b := (0 + ((-1) + N) : ℝ)) (d := (0 + (-1 / 2 : ℝ) : ℝ))
    (A := (2 + q)) (B := ((-2) + N)) (D := (-1 / 2 : ℝ)) (L := 4*N)
    hX hX1 hY hm hmX hK hcurve hb he (by linarith only [ha])
    (by linarith only [hN])
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  ring_nf at ht0 ht1 ht2 ⊢
  linarith only [ht0, ht1, ht2]

/-- One explicit monomial certificate for arXiv v1 L.1833. -/
private theorem radiusThird_term_6 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    X ^ ((1 + q) + 0 : ℝ) * Y ^ (0 + ((-2) + (2 * N)) : ℝ) * m ^ (0 + 0 : ℝ) ≤ (1+K) ^ (4*N) * (X ^ (3*q+4) + X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) + Y ^ (2*N-3)) := by
  intro q
  let beta := (6 * N - 1) / (4 * N ^ 2)
  let T := X ^ (3*q+4) + X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) + Y ^ (2*N-3)
  let W := (1+K) ^ (4*N) * T
  have hN0 : N ≠ 0 := by linarith
  have hz : 0 ≤ N - 4 := by linarith
  have ht0 : 0 ≤ X ^ (3*q+4) := by positivity
  have ht1 : 0 ≤ X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) := by positivity
  have ht2 : 0 ≤ Y ^ (2*N-3) := by positivity
  have hb : (((-2) + N) : ℝ) ≤ (0 + ((-2) + (2 * N)) : ℝ) := by linarith only [hN]
  have he : 0 ≤ beta * ((0 + ((-2) + (2 * N)) : ℝ) - ((-2) + N)) + (0 + 0 : ℝ) - (-1 / 2 : ℝ) := by
    have hid : beta * ((0 + ((-2) + (2 * N)) : ℝ) - ((-2) + N)) + (0 + 0 : ℝ) - (-1 / 2 : ℝ) = (31 + (8 * (N - 4))) / (4 * N) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have ha : 0 ≤ ((1 + q) + 0 : ℝ) + (beta * ((0 + ((-2) + (2 * N)) : ℝ) - ((-2) + N)) + (0 + 0 : ℝ) - (-1 / 2 : ℝ)) - (2 + q) := by
    have hid : ((1 + q) + 0 : ℝ) + (beta * ((0 + ((-2) + (2 * N)) : ℝ) - ((-2) + N)) + (0 + 0 : ℝ) - (-1 / 2 : ℝ)) - (2 + q) = (15 + (4 * (N - 4))) / (4 * N) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have hh := monomial_le_common (a := ((1 + q) + 0 : ℝ)) (b := (0 + ((-2) + (2 * N)) : ℝ)) (d := (0 + 0 : ℝ))
    (A := (2 + q)) (B := ((-2) + N)) (D := (-1 / 2 : ℝ)) (L := 4*N)
    hX hX1 hY hm hmX hK hcurve hb he (by linarith only [ha])
    (by linarith only [hN])
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  ring_nf at ht0 ht1 ht2 ⊢
  linarith only [ht0, ht1, ht2]

/-- One explicit monomial certificate for arXiv v1 L.1833. -/
private theorem radiusThird_term_7 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    X ^ (0 + (3 + (2 * q)) : ℝ) * Y ^ (((-1) + N) + 0 : ℝ) * m ^ ((-1 / 2 : ℝ) + 0 : ℝ) ≤ (1+K) ^ (4*N) * (X ^ (3*q+4) + X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) + Y ^ (2*N-3)) := by
  intro q
  let beta := (6 * N - 1) / (4 * N ^ 2)
  let T := X ^ (3*q+4) + X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) + Y ^ (2*N-3)
  let W := (1+K) ^ (4*N) * T
  have hN0 : N ≠ 0 := by linarith
  have hz : 0 ≤ N - 4 := by linarith
  have ht0 : 0 ≤ X ^ (3*q+4) := by positivity
  have ht1 : 0 ≤ X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) := by positivity
  have ht2 : 0 ≤ Y ^ (2*N-3) := by positivity
  have hb : (((-2) + N) : ℝ) ≤ (((-1) + N) + 0 : ℝ) := by linarith only [hN]
  have he : 0 ≤ beta * ((((-1) + N) + 0 : ℝ) - ((-2) + N)) + ((-1 / 2 : ℝ) + 0 : ℝ) - (-1 / 2 : ℝ) := by
    have hid : beta * ((((-1) + N) + 0 : ℝ) - ((-2) + N)) + ((-1 / 2 : ℝ) + 0 : ℝ) - (-1 / 2 : ℝ) = (23 + (6 * (N - 4))) / (4 * (N ^ 2)) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have ha : 0 ≤ (0 + (3 + (2 * q)) : ℝ) + (beta * ((((-1) + N) + 0 : ℝ) - ((-2) + N)) + ((-1 / 2 : ℝ) + 0 : ℝ) - (-1 / 2 : ℝ)) - (2 + q) := by
    have hid : (0 + (3 + (2 * q)) : ℝ) + (beta * ((((-1) + N) + 0 : ℝ) - ((-2) + N)) + ((-1 / 2 : ℝ) + 0 : ℝ) - (-1 / 2 : ℝ)) - (2 + q) = (143 + (8 * ((N - 4) ^ 2)) + (68 * (N - 4))) / (4 * (N ^ 2)) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have hh := monomial_le_common (a := (0 + (3 + (2 * q)) : ℝ)) (b := (((-1) + N) + 0 : ℝ)) (d := ((-1 / 2 : ℝ) + 0 : ℝ))
    (A := (2 + q)) (B := ((-2) + N)) (D := (-1 / 2 : ℝ)) (L := 4*N)
    hX hX1 hY hm hmX hK hcurve hb he (by linarith only [ha])
    (by linarith only [hN])
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  ring_nf at ht0 ht1 ht2 ⊢
  linarith only [ht0, ht1, ht2]

/-- One explicit monomial certificate for arXiv v1 L.1833. -/
private theorem radiusThird_term_8 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    X ^ (0 + (2 + q) : ℝ) * Y ^ (((-1) + N) + ((-1) + N) : ℝ) * m ^ ((-1 / 2 : ℝ) + (-1 / 2 : ℝ) : ℝ) ≤ (1+K) ^ (4*N) * (X ^ (3*q+4) + X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) + Y ^ (2*N-3)) := by
  intro q
  let beta := (6 * N - 1) / (4 * N ^ 2)
  let T := X ^ (3*q+4) + X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) + Y ^ (2*N-3)
  let W := (1+K) ^ (4*N) * T
  have hN0 : N ≠ 0 := by linarith
  have hz : 0 ≤ N - 4 := by linarith
  have ht0 : 0 ≤ X ^ (3*q+4) := by positivity
  have ht1 : 0 ≤ X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) := by positivity
  have ht2 : 0 ≤ Y ^ (2*N-3) := by positivity
  have hb : (((-2) + N) : ℝ) ≤ (((-1) + N) + ((-1) + N) : ℝ) := by linarith only [hN]
  have he : 0 ≤ beta * ((((-1) + N) + ((-1) + N) : ℝ) - ((-2) + N)) + ((-1 / 2 : ℝ) + (-1 / 2 : ℝ) : ℝ) - (-1 / 2 : ℝ) := by
    have hid : beta * ((((-1) + N) + ((-1) + N) : ℝ) - ((-2) + N)) + ((-1 / 2 : ℝ) + (-1 / 2 : ℝ) : ℝ) - (-1 / 2 : ℝ) = (15 + (4 * (N - 4))) / (4 * N) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have ha : 0 ≤ (0 + (2 + q) : ℝ) + (beta * ((((-1) + N) + ((-1) + N) : ℝ) - ((-2) + N)) + ((-1 / 2 : ℝ) + (-1 / 2 : ℝ) : ℝ) - (-1 / 2 : ℝ)) - (2 + q) := by
    have hid : (0 + (2 + q) : ℝ) + (beta * ((((-1) + N) + ((-1) + N) : ℝ) - ((-2) + N)) + ((-1 / 2 : ℝ) + (-1 / 2 : ℝ) : ℝ) - (-1 / 2 : ℝ)) - (2 + q) = (15 + (4 * (N - 4))) / (4 * N) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have hh := monomial_le_common (a := (0 + (2 + q) : ℝ)) (b := (((-1) + N) + ((-1) + N) : ℝ)) (d := ((-1 / 2 : ℝ) + (-1 / 2 : ℝ) : ℝ))
    (A := (2 + q)) (B := ((-2) + N)) (D := (-1 / 2 : ℝ)) (L := 4*N)
    hX hX1 hY hm hmX hK hcurve hb he (by linarith only [ha])
    (by linarith only [hN])
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  ring_nf at ht0 ht1 ht2 ⊢
  linarith only [ht0, ht1, ht2]

/-- One explicit monomial certificate for arXiv v1 L.1833. -/
private theorem radiusThird_term_9 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    X ^ (0 + 0 : ℝ) * Y ^ (((-1) + N) + ((-2) + (2 * N)) : ℝ) * m ^ ((-1 / 2 : ℝ) + 0 : ℝ) ≤ (1+K) ^ (4*N) * (X ^ (3*q+4) + X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) + Y ^ (2*N-3)) := by
  intro q
  let beta := (6 * N - 1) / (4 * N ^ 2)
  let T := X ^ (3*q+4) + X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) + Y ^ (2*N-3)
  let W := (1+K) ^ (4*N) * T
  have hN0 : N ≠ 0 := by linarith
  have hz : 0 ≤ N - 4 := by linarith
  have ht0 : 0 ≤ X ^ (3*q+4) := by positivity
  have ht1 : 0 ≤ X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) := by positivity
  have ht2 : 0 ≤ Y ^ (2*N-3) := by positivity
  have hb : (((-3) + (2 * N)) : ℝ) ≤ (((-1) + N) + ((-2) + (2 * N)) : ℝ) := by linarith only [hN]
  have he : 0 ≤ beta * ((((-1) + N) + ((-2) + (2 * N)) : ℝ) - ((-3) + (2 * N))) + ((-1 / 2 : ℝ) + 0 : ℝ) - 0 := by
    have hid : beta * ((((-1) + N) + ((-2) + (2 * N)) : ℝ) - ((-3) + (2 * N))) + ((-1 / 2 : ℝ) + 0 : ℝ) - 0 = (15 + (4 * (N - 4))) / (4 * N) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have ha : 0 ≤ (0 + 0 : ℝ) + (beta * ((((-1) + N) + ((-2) + (2 * N)) : ℝ) - ((-3) + (2 * N))) + ((-1 / 2 : ℝ) + 0 : ℝ) - 0) - 0 := by
    have hid : (0 + 0 : ℝ) + (beta * ((((-1) + N) + ((-2) + (2 * N)) : ℝ) - ((-3) + (2 * N))) + ((-1 / 2 : ℝ) + 0 : ℝ) - 0) - 0 = (15 + (4 * (N - 4))) / (4 * N) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have hh := monomial_le_common (a := (0 + 0 : ℝ)) (b := (((-1) + N) + ((-2) + (2 * N)) : ℝ)) (d := ((-1 / 2 : ℝ) + 0 : ℝ))
    (A := 0) (B := ((-3) + (2 * N))) (D := 0) (L := 4*N)
    hX hX1 hY hm hmX hK hcurve hb he (by linarith only [ha])
    (by linarith only [hN])
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [Real.rpow_zero, one_mul, mul_one]
  ring_nf at ht0 ht1 ht2 ⊢
  linarith only [ht0, ht1, ht2]

/-- One explicit monomial certificate for arXiv v1 L.1833. -/
private theorem radiusThird_term_10 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    X ^ ((2 + q) + (1 + q) + (1 + q) : ℝ) * Y ^ (0 + 0 + 0 : ℝ) * m ^ (0 + 0 + 0 : ℝ) ≤ (1+K) ^ (4*N) * (X ^ (3*q+4) + X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) + Y ^ (2*N-3)) := by
  intro q
  let beta := (6 * N - 1) / (4 * N ^ 2)
  let T := X ^ (3*q+4) + X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) + Y ^ (2*N-3)
  let W := (1+K) ^ (4*N) * T
  have hN0 : N ≠ 0 := by linarith
  have hz : 0 ≤ N - 4 := by linarith
  have ht0 : 0 ≤ X ^ (3*q+4) := by positivity
  have ht1 : 0 ≤ X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) := by positivity
  have ht2 : 0 ≤ Y ^ (2*N-3) := by positivity
  have hb : (0 : ℝ) ≤ (0 + 0 + 0 : ℝ) := by linarith only [hN]
  have he : 0 ≤ beta * ((0 + 0 + 0 : ℝ) - 0) + (0 + 0 + 0 : ℝ) - 0 := by
    have hid : beta * ((0 + 0 + 0 : ℝ) - 0) + (0 + 0 + 0 : ℝ) - 0 = 0 / 1 := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have ha : 0 ≤ ((2 + q) + (1 + q) + (1 + q) : ℝ) + (beta * ((0 + 0 + 0 : ℝ) - 0) + (0 + 0 + 0 : ℝ) - 0) - (4 + (3 * q)) := by
    have hid : ((2 + q) + (1 + q) + (1 + q) : ℝ) + (beta * ((0 + 0 + 0 : ℝ) - 0) + (0 + 0 + 0 : ℝ) - 0) - (4 + (3 * q)) = 0 / 1 := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have hh := monomial_le_common (a := ((2 + q) + (1 + q) + (1 + q) : ℝ)) (b := (0 + 0 + 0 : ℝ)) (d := (0 + 0 + 0 : ℝ))
    (A := (4 + (3 * q))) (B := 0) (D := 0) (L := 4*N)
    hX hX1 hY hm hmX hK hcurve hb he (by linarith only [ha])
    (by linarith only [hN])
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [Real.rpow_zero, mul_one]
  ring_nf at ht0 ht1 ht2 ⊢
  linarith only [ht0, ht1, ht2]

/-- One explicit monomial certificate for arXiv v1 L.1833. -/
private theorem radiusThird_term_11 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    X ^ ((2 + q) + (1 + q) + (-1 / 2 : ℝ) : ℝ) * Y ^ (0 + 0 + ((-1) + N) : ℝ) * m ^ (0 + 0 + 0 : ℝ) ≤ (1+K) ^ (4*N) * (X ^ (3*q+4) + X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) + Y ^ (2*N-3)) := by
  intro q
  let beta := (6 * N - 1) / (4 * N ^ 2)
  let T := X ^ (3*q+4) + X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) + Y ^ (2*N-3)
  let W := (1+K) ^ (4*N) * T
  have hN0 : N ≠ 0 := by linarith
  have hz : 0 ≤ N - 4 := by linarith
  have ht0 : 0 ≤ X ^ (3*q+4) := by positivity
  have ht1 : 0 ≤ X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) := by positivity
  have ht2 : 0 ≤ Y ^ (2*N-3) := by positivity
  have hb : (((-2) + N) : ℝ) ≤ (0 + 0 + ((-1) + N) : ℝ) := by linarith only [hN]
  have he : 0 ≤ beta * ((0 + 0 + ((-1) + N) : ℝ) - ((-2) + N)) + (0 + 0 + 0 : ℝ) - (-1 / 2 : ℝ) := by
    have hid : beta * ((0 + 0 + ((-1) + N) : ℝ) - ((-2) + N)) + (0 + 0 + 0 : ℝ) - (-1 / 2 : ℝ) = (55 + (2 * ((N - 4) ^ 2)) + (22 * (N - 4))) / (4 * (N ^ 2)) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have ha : 0 ≤ ((2 + q) + (1 + q) + (-1 / 2 : ℝ) : ℝ) + (beta * ((0 + 0 + ((-1) + N) : ℝ) - ((-2) + N)) + (0 + 0 + 0 : ℝ) - (-1 / 2 : ℝ)) - (2 + q) := by
    have hid : ((2 + q) + (1 + q) + (-1 / 2 : ℝ) : ℝ) + (beta * ((0 + 0 + ((-1) + N) : ℝ) - ((-2) + N)) + (0 + 0 + 0 : ℝ) - (-1 / 2 : ℝ)) - (2 + q) = (143 + (8 * ((N - 4) ^ 2)) + (68 * (N - 4))) / (4 * (N ^ 2)) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have hh := monomial_le_common (a := ((2 + q) + (1 + q) + (-1 / 2 : ℝ) : ℝ)) (b := (0 + 0 + ((-1) + N) : ℝ)) (d := (0 + 0 + 0 : ℝ))
    (A := (2 + q)) (B := ((-2) + N)) (D := (-1 / 2 : ℝ)) (L := 4*N)
    hX hX1 hY hm hmX hK hcurve hb he (by linarith only [ha])
    (by linarith only [hN])
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  ring_nf at ht0 ht1 ht2 ⊢
  linarith only [ht0, ht1, ht2]

/-- One explicit monomial certificate for arXiv v1 L.1833. -/
private theorem radiusThird_term_12 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    X ^ ((2 + q) + (-1 / 2 : ℝ) + (1 + q) : ℝ) * Y ^ (0 + ((-1) + N) + 0 : ℝ) * m ^ (0 + 0 + 0 : ℝ) ≤ (1+K) ^ (4*N) * (X ^ (3*q+4) + X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) + Y ^ (2*N-3)) := by
  intro q
  let beta := (6 * N - 1) / (4 * N ^ 2)
  let T := X ^ (3*q+4) + X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) + Y ^ (2*N-3)
  let W := (1+K) ^ (4*N) * T
  have hN0 : N ≠ 0 := by linarith
  have hz : 0 ≤ N - 4 := by linarith
  have ht0 : 0 ≤ X ^ (3*q+4) := by positivity
  have ht1 : 0 ≤ X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) := by positivity
  have ht2 : 0 ≤ Y ^ (2*N-3) := by positivity
  have hb : (((-2) + N) : ℝ) ≤ (0 + ((-1) + N) + 0 : ℝ) := by linarith only [hN]
  have he : 0 ≤ beta * ((0 + ((-1) + N) + 0 : ℝ) - ((-2) + N)) + (0 + 0 + 0 : ℝ) - (-1 / 2 : ℝ) := by
    have hid : beta * ((0 + ((-1) + N) + 0 : ℝ) - ((-2) + N)) + (0 + 0 + 0 : ℝ) - (-1 / 2 : ℝ) = (55 + (2 * ((N - 4) ^ 2)) + (22 * (N - 4))) / (4 * (N ^ 2)) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have ha : 0 ≤ ((2 + q) + (-1 / 2 : ℝ) + (1 + q) : ℝ) + (beta * ((0 + ((-1) + N) + 0 : ℝ) - ((-2) + N)) + (0 + 0 + 0 : ℝ) - (-1 / 2 : ℝ)) - (2 + q) := by
    have hid : ((2 + q) + (-1 / 2 : ℝ) + (1 + q) : ℝ) + (beta * ((0 + ((-1) + N) + 0 : ℝ) - ((-2) + N)) + (0 + 0 + 0 : ℝ) - (-1 / 2 : ℝ)) - (2 + q) = (143 + (8 * ((N - 4) ^ 2)) + (68 * (N - 4))) / (4 * (N ^ 2)) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have hh := monomial_le_common (a := ((2 + q) + (-1 / 2 : ℝ) + (1 + q) : ℝ)) (b := (0 + ((-1) + N) + 0 : ℝ)) (d := (0 + 0 + 0 : ℝ))
    (A := (2 + q)) (B := ((-2) + N)) (D := (-1 / 2 : ℝ)) (L := 4*N)
    hX hX1 hY hm hmX hK hcurve hb he (by linarith only [ha])
    (by linarith only [hN])
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  ring_nf at ht0 ht1 ht2 ⊢
  linarith only [ht0, ht1, ht2]

/-- One explicit monomial certificate for arXiv v1 L.1833. -/
private theorem radiusThird_term_13 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    X ^ ((2 + q) + (-1 / 2 : ℝ) + (-1 / 2 : ℝ) : ℝ) * Y ^ (0 + ((-1) + N) + ((-1) + N) : ℝ) * m ^ (0 + 0 + 0 : ℝ) ≤ (1+K) ^ (4*N) * (X ^ (3*q+4) + X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) + Y ^ (2*N-3)) := by
  intro q
  let beta := (6 * N - 1) / (4 * N ^ 2)
  let T := X ^ (3*q+4) + X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) + Y ^ (2*N-3)
  let W := (1+K) ^ (4*N) * T
  have hN0 : N ≠ 0 := by linarith
  have hz : 0 ≤ N - 4 := by linarith
  have ht0 : 0 ≤ X ^ (3*q+4) := by positivity
  have ht1 : 0 ≤ X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) := by positivity
  have ht2 : 0 ≤ Y ^ (2*N-3) := by positivity
  have hb : (((-2) + N) : ℝ) ≤ (0 + ((-1) + N) + ((-1) + N) : ℝ) := by linarith only [hN]
  have he : 0 ≤ beta * ((0 + ((-1) + N) + ((-1) + N) : ℝ) - ((-2) + N)) + (0 + 0 + 0 : ℝ) - (-1 / 2 : ℝ) := by
    have hid : beta * ((0 + ((-1) + N) + ((-1) + N) : ℝ) - ((-2) + N)) + (0 + 0 + 0 : ℝ) - (-1 / 2 : ℝ) = (31 + (8 * (N - 4))) / (4 * N) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have ha : 0 ≤ ((2 + q) + (-1 / 2 : ℝ) + (-1 / 2 : ℝ) : ℝ) + (beta * ((0 + ((-1) + N) + ((-1) + N) : ℝ) - ((-2) + N)) + (0 + 0 + 0 : ℝ) - (-1 / 2 : ℝ)) - (2 + q) := by
    have hid : ((2 + q) + (-1 / 2 : ℝ) + (-1 / 2 : ℝ) : ℝ) + (beta * ((0 + ((-1) + N) + ((-1) + N) : ℝ) - ((-2) + N)) + (0 + 0 + 0 : ℝ) - (-1 / 2 : ℝ)) - (2 + q) = (15 + (4 * (N - 4))) / (4 * N) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have hh := monomial_le_common (a := ((2 + q) + (-1 / 2 : ℝ) + (-1 / 2 : ℝ) : ℝ)) (b := (0 + ((-1) + N) + ((-1) + N) : ℝ)) (d := (0 + 0 + 0 : ℝ))
    (A := (2 + q)) (B := ((-2) + N)) (D := (-1 / 2 : ℝ)) (L := 4*N)
    hX hX1 hY hm hmX hK hcurve hb he (by linarith only [ha])
    (by linarith only [hN])
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  ring_nf at ht0 ht1 ht2 ⊢
  linarith only [ht0, ht1, ht2]

/-- One explicit monomial certificate for arXiv v1 L.1833. -/
private theorem radiusThird_term_14 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    X ^ (0 + (1 + q) + (1 + q) : ℝ) * Y ^ (((-1) + (2 * N)) + 0 + 0 : ℝ) * m ^ (0 + 0 + 0 : ℝ) ≤ (1+K) ^ (4*N) * (X ^ (3*q+4) + X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) + Y ^ (2*N-3)) := by
  intro q
  let beta := (6 * N - 1) / (4 * N ^ 2)
  let T := X ^ (3*q+4) + X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) + Y ^ (2*N-3)
  let W := (1+K) ^ (4*N) * T
  have hN0 : N ≠ 0 := by linarith
  have hz : 0 ≤ N - 4 := by linarith
  have ht0 : 0 ≤ X ^ (3*q+4) := by positivity
  have ht1 : 0 ≤ X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) := by positivity
  have ht2 : 0 ≤ Y ^ (2*N-3) := by positivity
  have hb : (((-2) + N) : ℝ) ≤ (((-1) + (2 * N)) + 0 + 0 : ℝ) := by linarith only [hN]
  have he : 0 ≤ beta * ((((-1) + (2 * N)) + 0 + 0 : ℝ) - ((-2) + N)) + (0 + 0 + 0 : ℝ) - (-1 / 2 : ℝ) := by
    have hid : beta * ((((-1) + (2 * N)) + 0 + 0 : ℝ) - ((-2) + N)) + (0 + 0 + 0 : ℝ) - (-1 / 2 : ℝ) = (147 + (8 * ((N - 4) ^ 2)) + (69 * (N - 4))) / (4 * (N ^ 2)) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have ha : 0 ≤ (0 + (1 + q) + (1 + q) : ℝ) + (beta * ((((-1) + (2 * N)) + 0 + 0 : ℝ) - ((-2) + N)) + (0 + 0 + 0 : ℝ) - (-1 / 2 : ℝ)) - (2 + q) := by
    have hid : (0 + (1 + q) + (1 + q) : ℝ) + (beta * ((((-1) + (2 * N)) + 0 + 0 : ℝ) - ((-2) + N)) + (0 + 0 + 0 : ℝ) - (-1 / 2 : ℝ)) - (2 + q) = (203 + (12 * ((N - 4) ^ 2)) + (99 * (N - 4))) / (4 * (N ^ 2)) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have hh := monomial_le_common (a := (0 + (1 + q) + (1 + q) : ℝ)) (b := (((-1) + (2 * N)) + 0 + 0 : ℝ)) (d := (0 + 0 + 0 : ℝ))
    (A := (2 + q)) (B := ((-2) + N)) (D := (-1 / 2 : ℝ)) (L := 4*N)
    hX hX1 hY hm hmX hK hcurve hb he (by linarith only [ha])
    (by linarith only [hN])
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  ring_nf at ht0 ht1 ht2 ⊢
  linarith only [ht0, ht1, ht2]

/-- One explicit monomial certificate for arXiv v1 L.1833. -/
private theorem radiusThird_term_15 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    X ^ (0 + (1 + q) + (-1 / 2 : ℝ) : ℝ) * Y ^ (((-1) + (2 * N)) + 0 + ((-1) + N) : ℝ) * m ^ (0 + 0 + 0 : ℝ) ≤ (1+K) ^ (4*N) * (X ^ (3*q+4) + X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) + Y ^ (2*N-3)) := by
  intro q
  let beta := (6 * N - 1) / (4 * N ^ 2)
  let T := X ^ (3*q+4) + X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) + Y ^ (2*N-3)
  let W := (1+K) ^ (4*N) * T
  have hN0 : N ≠ 0 := by linarith
  have hz : 0 ≤ N - 4 := by linarith
  have ht0 : 0 ≤ X ^ (3*q+4) := by positivity
  have ht1 : 0 ≤ X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) := by positivity
  have ht2 : 0 ≤ Y ^ (2*N-3) := by positivity
  have hb : (((-2) + N) : ℝ) ≤ (((-1) + (2 * N)) + 0 + ((-1) + N) : ℝ) := by linarith only [hN]
  have he : 0 ≤ beta * ((((-1) + (2 * N)) + 0 + ((-1) + N) : ℝ) - ((-2) + N)) + (0 + 0 + 0 : ℝ) - (-1 / 2 : ℝ) := by
    have hid : beta * ((((-1) + (2 * N)) + 0 + ((-1) + N) : ℝ) - ((-2) + N)) + (0 + 0 + 0 : ℝ) - (-1 / 2 : ℝ) = (27 + (7 * (N - 4))) / (2 * N) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have ha : 0 ≤ (0 + (1 + q) + (-1 / 2 : ℝ) : ℝ) + (beta * ((((-1) + (2 * N)) + 0 + ((-1) + N) : ℝ) - ((-2) + N)) + (0 + 0 + 0 : ℝ) - (-1 / 2 : ℝ)) - (2 + q) := by
    have hid : (0 + (1 + q) + (-1 / 2 : ℝ) : ℝ) + (beta * ((((-1) + (2 * N)) + 0 + ((-1) + N) : ℝ) - ((-2) + N)) + (0 + 0 + 0 : ℝ) - (-1 / 2 : ℝ)) - (2 + q) = (15 + (4 * (N - 4))) / (2 * N) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have hh := monomial_le_common (a := (0 + (1 + q) + (-1 / 2 : ℝ) : ℝ)) (b := (((-1) + (2 * N)) + 0 + ((-1) + N) : ℝ)) (d := (0 + 0 + 0 : ℝ))
    (A := (2 + q)) (B := ((-2) + N)) (D := (-1 / 2 : ℝ)) (L := 4*N)
    hX hX1 hY hm hmX hK hcurve hb he (by linarith only [ha])
    (by linarith only [hN])
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  ring_nf at ht0 ht1 ht2 ⊢
  linarith only [ht0, ht1, ht2]

/-- One explicit monomial certificate for arXiv v1 L.1833. -/
private theorem radiusThird_term_16 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    X ^ (0 + (-1 / 2 : ℝ) + (1 + q) : ℝ) * Y ^ (((-1) + (2 * N)) + ((-1) + N) + 0 : ℝ) * m ^ (0 + 0 + 0 : ℝ) ≤ (1+K) ^ (4*N) * (X ^ (3*q+4) + X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) + Y ^ (2*N-3)) := by
  intro q
  let beta := (6 * N - 1) / (4 * N ^ 2)
  let T := X ^ (3*q+4) + X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) + Y ^ (2*N-3)
  let W := (1+K) ^ (4*N) * T
  have hN0 : N ≠ 0 := by linarith
  have hz : 0 ≤ N - 4 := by linarith
  have ht0 : 0 ≤ X ^ (3*q+4) := by positivity
  have ht1 : 0 ≤ X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) := by positivity
  have ht2 : 0 ≤ Y ^ (2*N-3) := by positivity
  have hb : (((-2) + N) : ℝ) ≤ (((-1) + (2 * N)) + ((-1) + N) + 0 : ℝ) := by linarith only [hN]
  have he : 0 ≤ beta * ((((-1) + (2 * N)) + ((-1) + N) + 0 : ℝ) - ((-2) + N)) + (0 + 0 + 0 : ℝ) - (-1 / 2 : ℝ) := by
    have hid : beta * ((((-1) + (2 * N)) + ((-1) + N) + 0 : ℝ) - ((-2) + N)) + (0 + 0 + 0 : ℝ) - (-1 / 2 : ℝ) = (27 + (7 * (N - 4))) / (2 * N) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have ha : 0 ≤ (0 + (-1 / 2 : ℝ) + (1 + q) : ℝ) + (beta * ((((-1) + (2 * N)) + ((-1) + N) + 0 : ℝ) - ((-2) + N)) + (0 + 0 + 0 : ℝ) - (-1 / 2 : ℝ)) - (2 + q) := by
    have hid : (0 + (-1 / 2 : ℝ) + (1 + q) : ℝ) + (beta * ((((-1) + (2 * N)) + ((-1) + N) + 0 : ℝ) - ((-2) + N)) + (0 + 0 + 0 : ℝ) - (-1 / 2 : ℝ)) - (2 + q) = (15 + (4 * (N - 4))) / (2 * N) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have hh := monomial_le_common (a := (0 + (-1 / 2 : ℝ) + (1 + q) : ℝ)) (b := (((-1) + (2 * N)) + ((-1) + N) + 0 : ℝ)) (d := (0 + 0 + 0 : ℝ))
    (A := (2 + q)) (B := ((-2) + N)) (D := (-1 / 2 : ℝ)) (L := 4*N)
    hX hX1 hY hm hmX hK hcurve hb he (by linarith only [ha])
    (by linarith only [hN])
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  ring_nf at ht0 ht1 ht2 ⊢
  linarith only [ht0, ht1, ht2]

/-- One explicit monomial certificate for arXiv v1 L.1833. -/
private theorem radiusThird_term_17 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    X ^ (0 + (-1 / 2 : ℝ) + (-1 / 2 : ℝ) : ℝ) * Y ^ (((-1) + (2 * N)) + ((-1) + N) + ((-1) + N) : ℝ) * m ^ (0 + 0 + 0 : ℝ) ≤ (1+K) ^ (4*N) * (X ^ (3*q+4) + X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) + Y ^ (2*N-3)) := by
  intro q
  let beta := (6 * N - 1) / (4 * N ^ 2)
  let T := X ^ (3*q+4) + X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) + Y ^ (2*N-3)
  let W := (1+K) ^ (4*N) * T
  have hN0 : N ≠ 0 := by linarith
  have hz : 0 ≤ N - 4 := by linarith
  have ht0 : 0 ≤ X ^ (3*q+4) := by positivity
  have ht1 : 0 ≤ X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) := by positivity
  have ht2 : 0 ≤ Y ^ (2*N-3) := by positivity
  have hb : (((-2) + N) : ℝ) ≤ (((-1) + (2 * N)) + ((-1) + N) + ((-1) + N) : ℝ) := by linarith only [hN]
  have he : 0 ≤ beta * ((((-1) + (2 * N)) + ((-1) + N) + ((-1) + N) : ℝ) - ((-2) + N)) + (0 + 0 + 0 : ℝ) - (-1 / 2 : ℝ) := by
    have hid : beta * ((((-1) + (2 * N)) + ((-1) + N) + ((-1) + N) : ℝ) - ((-2) + N)) + (0 + 0 + 0 : ℝ) - (-1 / 2 : ℝ) = (285 + (20 * ((N - 4) ^ 2)) + (151 * (N - 4))) / (4 * (N ^ 2)) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have ha : 0 ≤ (0 + (-1 / 2 : ℝ) + (-1 / 2 : ℝ) : ℝ) + (beta * ((((-1) + (2 * N)) + ((-1) + N) + ((-1) + N) : ℝ) - ((-2) + N)) + (0 + 0 + 0 : ℝ) - (-1 / 2 : ℝ)) - (2 + q) := by
    have hid : (0 + (-1 / 2 : ℝ) + (-1 / 2 : ℝ) : ℝ) + (beta * ((((-1) + (2 * N)) + ((-1) + N) + ((-1) + N) : ℝ) - ((-2) + N)) + (0 + 0 + 0 : ℝ) - (-1 / 2 : ℝ)) - (2 + q) = (37 + (4 * ((N - 4) ^ 2)) + (25 * (N - 4))) / (4 * (N ^ 2)) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have hh := monomial_le_common (a := (0 + (-1 / 2 : ℝ) + (-1 / 2 : ℝ) : ℝ)) (b := (((-1) + (2 * N)) + ((-1) + N) + ((-1) + N) : ℝ)) (d := (0 + 0 + 0 : ℝ))
    (A := (2 + q)) (B := ((-2) + N)) (D := (-1 / 2 : ℝ)) (L := 4*N)
    hX hX1 hY hm hmX hK hcurve hb he (by linarith only [ha])
    (by linarith only [hN])
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  ring_nf at ht0 ht1 ht2 ⊢
  linarith only [ht0, ht1, ht2]

/-- One explicit monomial certificate for arXiv v1 L.1833. -/
private theorem radiusThird_term_18 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    X ^ (1 + (1 + q) + (2 + (2 * q)) : ℝ) * Y ^ (0 + 0 + 0 : ℝ) * m ^ (0 + 0 + 0 : ℝ) ≤ (1+K) ^ (4*N) * (X ^ (3*q+4) + X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) + Y ^ (2*N-3)) := by
  intro q
  let beta := (6 * N - 1) / (4 * N ^ 2)
  let T := X ^ (3*q+4) + X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) + Y ^ (2*N-3)
  let W := (1+K) ^ (4*N) * T
  have hN0 : N ≠ 0 := by linarith
  have hz : 0 ≤ N - 4 := by linarith
  have ht0 : 0 ≤ X ^ (3*q+4) := by positivity
  have ht1 : 0 ≤ X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) := by positivity
  have ht2 : 0 ≤ Y ^ (2*N-3) := by positivity
  have hb : (0 : ℝ) ≤ (0 + 0 + 0 : ℝ) := by linarith only [hN]
  have he : 0 ≤ beta * ((0 + 0 + 0 : ℝ) - 0) + (0 + 0 + 0 : ℝ) - 0 := by
    have hid : beta * ((0 + 0 + 0 : ℝ) - 0) + (0 + 0 + 0 : ℝ) - 0 = 0 / 1 := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have ha : 0 ≤ (1 + (1 + q) + (2 + (2 * q)) : ℝ) + (beta * ((0 + 0 + 0 : ℝ) - 0) + (0 + 0 + 0 : ℝ) - 0) - (4 + (3 * q)) := by
    have hid : (1 + (1 + q) + (2 + (2 * q)) : ℝ) + (beta * ((0 + 0 + 0 : ℝ) - 0) + (0 + 0 + 0 : ℝ) - 0) - (4 + (3 * q)) = 0 / 1 := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have hh := monomial_le_common (a := (1 + (1 + q) + (2 + (2 * q)) : ℝ)) (b := (0 + 0 + 0 : ℝ)) (d := (0 + 0 + 0 : ℝ))
    (A := (4 + (3 * q))) (B := 0) (D := 0) (L := 4*N)
    hX hX1 hY hm hmX hK hcurve hb he (by linarith only [ha])
    (by linarith only [hN])
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [Real.rpow_zero, mul_one]
  ring_nf at ht0 ht1 ht2 ⊢
  linarith only [ht0, ht1, ht2]

/-- One explicit monomial certificate for arXiv v1 L.1833. -/
private theorem radiusThird_term_19 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    X ^ (1 + (1 + q) + (-1 / 2 : ℝ) : ℝ) * Y ^ (0 + 0 + ((-2) + N) : ℝ) * m ^ (0 + 0 + 0 : ℝ) ≤ (1+K) ^ (4*N) * (X ^ (3*q+4) + X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) + Y ^ (2*N-3)) := by
  intro q
  let beta := (6 * N - 1) / (4 * N ^ 2)
  let T := X ^ (3*q+4) + X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) + Y ^ (2*N-3)
  let W := (1+K) ^ (4*N) * T
  have hN0 : N ≠ 0 := by linarith
  have hz : 0 ≤ N - 4 := by linarith
  have ht0 : 0 ≤ X ^ (3*q+4) := by positivity
  have ht1 : 0 ≤ X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) := by positivity
  have ht2 : 0 ≤ Y ^ (2*N-3) := by positivity
  have hb : (((-2) + N) : ℝ) ≤ (0 + 0 + ((-2) + N) : ℝ) := by linarith only [hN]
  have he : 0 ≤ beta * ((0 + 0 + ((-2) + N) : ℝ) - ((-2) + N)) + (0 + 0 + 0 : ℝ) - (-1 / 2 : ℝ) := by
    have hid : beta * ((0 + 0 + ((-2) + N) : ℝ) - ((-2) + N)) + (0 + 0 + 0 : ℝ) - (-1 / 2 : ℝ) = 1 / 2 := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have ha : 0 ≤ (1 + (1 + q) + (-1 / 2 : ℝ) : ℝ) + (beta * ((0 + 0 + ((-2) + N) : ℝ) - ((-2) + N)) + (0 + 0 + 0 : ℝ) - (-1 / 2 : ℝ)) - (2 + q) := by
    have hid : (1 + (1 + q) + (-1 / 2 : ℝ) : ℝ) + (beta * ((0 + 0 + ((-2) + N) : ℝ) - ((-2) + N)) + (0 + 0 + 0 : ℝ) - (-1 / 2 : ℝ)) - (2 + q) = 0 / 1 := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have hh := monomial_le_common (a := (1 + (1 + q) + (-1 / 2 : ℝ) : ℝ)) (b := (0 + 0 + ((-2) + N) : ℝ)) (d := (0 + 0 + 0 : ℝ))
    (A := (2 + q)) (B := ((-2) + N)) (D := (-1 / 2 : ℝ)) (L := 4*N)
    hX hX1 hY hm hmX hK hcurve hb he (by linarith only [ha])
    (by linarith only [hN])
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  ring_nf at ht0 ht1 ht2 ⊢
  linarith only [ht0, ht1, ht2]

/-- One explicit monomial certificate for arXiv v1 L.1833. -/
private theorem radiusThird_term_20 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    X ^ (1 + (-1 / 2 : ℝ) + (2 + (2 * q)) : ℝ) * Y ^ (0 + ((-1) + N) + 0 : ℝ) * m ^ (0 + 0 + 0 : ℝ) ≤ (1+K) ^ (4*N) * (X ^ (3*q+4) + X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) + Y ^ (2*N-3)) := by
  intro q
  let beta := (6 * N - 1) / (4 * N ^ 2)
  let T := X ^ (3*q+4) + X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) + Y ^ (2*N-3)
  let W := (1+K) ^ (4*N) * T
  have hN0 : N ≠ 0 := by linarith
  have hz : 0 ≤ N - 4 := by linarith
  have ht0 : 0 ≤ X ^ (3*q+4) := by positivity
  have ht1 : 0 ≤ X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) := by positivity
  have ht2 : 0 ≤ Y ^ (2*N-3) := by positivity
  have hb : (((-2) + N) : ℝ) ≤ (0 + ((-1) + N) + 0 : ℝ) := by linarith only [hN]
  have he : 0 ≤ beta * ((0 + ((-1) + N) + 0 : ℝ) - ((-2) + N)) + (0 + 0 + 0 : ℝ) - (-1 / 2 : ℝ) := by
    have hid : beta * ((0 + ((-1) + N) + 0 : ℝ) - ((-2) + N)) + (0 + 0 + 0 : ℝ) - (-1 / 2 : ℝ) = (55 + (2 * ((N - 4) ^ 2)) + (22 * (N - 4))) / (4 * (N ^ 2)) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have ha : 0 ≤ (1 + (-1 / 2 : ℝ) + (2 + (2 * q)) : ℝ) + (beta * ((0 + ((-1) + N) + 0 : ℝ) - ((-2) + N)) + (0 + 0 + 0 : ℝ) - (-1 / 2 : ℝ)) - (2 + q) := by
    have hid : (1 + (-1 / 2 : ℝ) + (2 + (2 * q)) : ℝ) + (beta * ((0 + ((-1) + N) + 0 : ℝ) - ((-2) + N)) + (0 + 0 + 0 : ℝ) - (-1 / 2 : ℝ)) - (2 + q) = (143 + (8 * ((N - 4) ^ 2)) + (68 * (N - 4))) / (4 * (N ^ 2)) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have hh := monomial_le_common (a := (1 + (-1 / 2 : ℝ) + (2 + (2 * q)) : ℝ)) (b := (0 + ((-1) + N) + 0 : ℝ)) (d := (0 + 0 + 0 : ℝ))
    (A := (2 + q)) (B := ((-2) + N)) (D := (-1 / 2 : ℝ)) (L := 4*N)
    hX hX1 hY hm hmX hK hcurve hb he (by linarith only [ha])
    (by linarith only [hN])
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  ring_nf at ht0 ht1 ht2 ⊢
  linarith only [ht0, ht1, ht2]

/-- One explicit monomial certificate for arXiv v1 L.1833. -/
private theorem radiusThird_term_21 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    X ^ (1 + (-1 / 2 : ℝ) + (-1 / 2 : ℝ) : ℝ) * Y ^ (0 + ((-1) + N) + ((-2) + N) : ℝ) * m ^ (0 + 0 + 0 : ℝ) ≤ (1+K) ^ (4*N) * (X ^ (3*q+4) + X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) + Y ^ (2*N-3)) := by
  intro q
  let beta := (6 * N - 1) / (4 * N ^ 2)
  let T := X ^ (3*q+4) + X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) + Y ^ (2*N-3)
  let W := (1+K) ^ (4*N) * T
  have hN0 : N ≠ 0 := by linarith
  have hz : 0 ≤ N - 4 := by linarith
  have ht0 : 0 ≤ X ^ (3*q+4) := by positivity
  have ht1 : 0 ≤ X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) := by positivity
  have ht2 : 0 ≤ Y ^ (2*N-3) := by positivity
  have hb : (((-3) + (2 * N)) : ℝ) ≤ (0 + ((-1) + N) + ((-2) + N) : ℝ) := by linarith only [hN]
  have he : 0 ≤ beta * ((0 + ((-1) + N) + ((-2) + N) : ℝ) - ((-3) + (2 * N))) + (0 + 0 + 0 : ℝ) - 0 := by
    have hid : beta * ((0 + ((-1) + N) + ((-2) + N) : ℝ) - ((-3) + (2 * N))) + (0 + 0 + 0 : ℝ) - 0 = 0 / 1 := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have ha : 0 ≤ (1 + (-1 / 2 : ℝ) + (-1 / 2 : ℝ) : ℝ) + (beta * ((0 + ((-1) + N) + ((-2) + N) : ℝ) - ((-3) + (2 * N))) + (0 + 0 + 0 : ℝ) - 0) - 0 := by
    have hid : (1 + (-1 / 2 : ℝ) + (-1 / 2 : ℝ) : ℝ) + (beta * ((0 + ((-1) + N) + ((-2) + N) : ℝ) - ((-3) + (2 * N))) + (0 + 0 + 0 : ℝ) - 0) - 0 = 0 / 1 := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have hh := monomial_le_common (a := (1 + (-1 / 2 : ℝ) + (-1 / 2 : ℝ) : ℝ)) (b := (0 + ((-1) + N) + ((-2) + N) : ℝ)) (d := (0 + 0 + 0 : ℝ))
    (A := 0) (B := ((-3) + (2 * N))) (D := 0) (L := 4*N)
    hX hX1 hY hm hmX hK hcurve hb he (by linarith only [ha])
    (by linarith only [hN])
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [Real.rpow_zero, one_mul, mul_one]
  ring_nf at ht0 ht1 ht2 ⊢
  linarith only [ht0, ht1, ht2]

/-- Algebraic estimate for graph node #r-third-derivatives (arXiv v1 L.1833):
the complete Raychaudhuri polynomial's source weights are bounded by the
three printed powers. The coefficient is uniform on the two-variable region;
no pointwise monomial comparison is assumed. -/
theorem radiusThird_weight_product (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    (X ^ (2*q+2) + Y ^ (N-2) * m ^ (-1/2 : ℝ)) *
        (X ^ (q+2) + Y ^ (2*N-1)) +
      (X ^ (q+1) + Y ^ (N-1) * m ^ (-1/2 : ℝ)) *
        (X ^ (2*q+3) + X ^ (q+2) * Y ^ (N-1) * m ^ (-1/2 : ℝ) + Y ^ (2*N-2)) +
      (X ^ (q+2) + Y ^ (2*N-1)) * (X ^ (q+1) + X ^ (-1/2 : ℝ) * Y ^ (N-1)) ^ 2 +
      2 * X * (X ^ (q+1) + X ^ (-1/2 : ℝ) * Y ^ (N-1)) *
        (X ^ (2*q+2) + X ^ (-1/2 : ℝ) * Y ^ (N-2)) ≤
      26 * (1+K) ^ (4*N) *
        (X ^ (3*q+4) + X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) + Y ^ (2*N-3)) := by
  intro q
  let beta := (6 * N - 1) / (4 * N ^ 2)
  let T := X ^ (3*q+4) + X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) + Y ^ (2*N-3)
  let W := (1+K) ^ (4*N) * T
  have hN0 : N ≠ 0 := by linarith
  have hz : 0 ≤ N - 4 := by linarith
  have ht0 : 0 ≤ X ^ (3*q+4) := by positivity
  have ht1 : 0 ≤ X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) := by positivity
  have ht2 : 0 ≤ Y ^ (2*N-3) := by positivity
  have e0 := radiusThird_term_0 N hN hX hX1 hY hm hmX hK hcurve
  have e1 := radiusThird_term_1 N hN hX hX1 hY hm hmX hK hcurve
  have e2 := radiusThird_term_2 N hN hX hX1 hY hm hmX hK hcurve
  have e3 := radiusThird_term_3 N hN hX hX1 hY hm hmX hK hcurve
  have e4 := radiusThird_term_4 N hN hX hX1 hY hm hmX hK hcurve
  have e5 := radiusThird_term_5 N hN hX hX1 hY hm hmX hK hcurve
  have e6 := radiusThird_term_6 N hN hX hX1 hY hm hmX hK hcurve
  have e7 := radiusThird_term_7 N hN hX hX1 hY hm hmX hK hcurve
  have e8 := radiusThird_term_8 N hN hX hX1 hY hm hmX hK hcurve
  have e9 := radiusThird_term_9 N hN hX hX1 hY hm hmX hK hcurve
  have e10 := radiusThird_term_10 N hN hX hX1 hY hm hmX hK hcurve
  have e11 := radiusThird_term_11 N hN hX hX1 hY hm hmX hK hcurve
  have e12 := radiusThird_term_12 N hN hX hX1 hY hm hmX hK hcurve
  have e13 := radiusThird_term_13 N hN hX hX1 hY hm hmX hK hcurve
  have e14 := radiusThird_term_14 N hN hX hX1 hY hm hmX hK hcurve
  have e15 := radiusThird_term_15 N hN hX hX1 hY hm hmX hK hcurve
  have e16 := radiusThird_term_16 N hN hX hX1 hY hm hmX hK hcurve
  have e17 := radiusThird_term_17 N hN hX hX1 hY hm hmX hK hcurve
  have e18 := radiusThird_term_18 N hN hX hX1 hY hm hmX hK hcurve
  have e19 := radiusThird_term_19 N hN hX hX1 hY hm hmX hK hcurve
  have e20 := radiusThird_term_20 N hN hX hX1 hY hm hmX hK hcurve
  have e21 := radiusThird_term_21 N hN hX hX1 hY hm hmX hK hcurve
  calc
    _ = (X ^ ((2 + (2 * q)) + (2 + q) : ℝ) * Y ^ (0 + 0 : ℝ) * m ^ (0 + 0 : ℝ)) +
        (X ^ ((2 + (2 * q)) + 0 : ℝ) * Y ^ (0 + ((-1) + (2 * N)) : ℝ) * m ^ (0 + 0 : ℝ)) +
        (X ^ (0 + (2 + q) : ℝ) * Y ^ (((-2) + N) + 0 : ℝ) * m ^ ((-1 / 2 : ℝ) + 0 : ℝ)) +
        (X ^ (0 + 0 : ℝ) * Y ^ (((-2) + N) + ((-1) + (2 * N)) : ℝ) * m ^ ((-1 / 2 : ℝ) + 0 : ℝ)) +
        (X ^ ((1 + q) + (3 + (2 * q)) : ℝ) * Y ^ (0 + 0 : ℝ) * m ^ (0 + 0 : ℝ)) +
        (X ^ ((1 + q) + (2 + q) : ℝ) * Y ^ (0 + ((-1) + N) : ℝ) * m ^ (0 + (-1 / 2 : ℝ) : ℝ)) +
        (X ^ ((1 + q) + 0 : ℝ) * Y ^ (0 + ((-2) + (2 * N)) : ℝ) * m ^ (0 + 0 : ℝ)) +
        (X ^ (0 + (3 + (2 * q)) : ℝ) * Y ^ (((-1) + N) + 0 : ℝ) * m ^ ((-1 / 2 : ℝ) + 0 : ℝ)) +
        (X ^ (0 + (2 + q) : ℝ) * Y ^ (((-1) + N) + ((-1) + N) : ℝ) * m ^ ((-1 / 2 : ℝ) + (-1 / 2 : ℝ) : ℝ)) +
        (X ^ (0 + 0 : ℝ) * Y ^ (((-1) + N) + ((-2) + (2 * N)) : ℝ) * m ^ ((-1 / 2 : ℝ) + 0 : ℝ)) +
        (X ^ ((2 + q) + (1 + q) + (1 + q) : ℝ) * Y ^ (0 + 0 + 0 : ℝ) * m ^ (0 + 0 + 0 : ℝ)) +
        (X ^ ((2 + q) + (1 + q) + (-1 / 2 : ℝ) : ℝ) * Y ^ (0 + 0 + ((-1) + N) : ℝ) * m ^ (0 + 0 + 0 : ℝ)) +
        (X ^ ((2 + q) + (-1 / 2 : ℝ) + (1 + q) : ℝ) * Y ^ (0 + ((-1) + N) + 0 : ℝ) * m ^ (0 + 0 + 0 : ℝ)) +
        (X ^ ((2 + q) + (-1 / 2 : ℝ) + (-1 / 2 : ℝ) : ℝ) * Y ^ (0 + ((-1) + N) + ((-1) + N) : ℝ) * m ^ (0 + 0 + 0 : ℝ)) +
        (X ^ (0 + (1 + q) + (1 + q) : ℝ) * Y ^ (((-1) + (2 * N)) + 0 + 0 : ℝ) * m ^ (0 + 0 + 0 : ℝ)) +
        (X ^ (0 + (1 + q) + (-1 / 2 : ℝ) : ℝ) * Y ^ (((-1) + (2 * N)) + 0 + ((-1) + N) : ℝ) * m ^ (0 + 0 + 0 : ℝ)) +
        (X ^ (0 + (-1 / 2 : ℝ) + (1 + q) : ℝ) * Y ^ (((-1) + (2 * N)) + ((-1) + N) + 0 : ℝ) * m ^ (0 + 0 + 0 : ℝ)) +
        (X ^ (0 + (-1 / 2 : ℝ) + (-1 / 2 : ℝ) : ℝ) * Y ^ (((-1) + (2 * N)) + ((-1) + N) + ((-1) + N) : ℝ) * m ^ (0 + 0 + 0 : ℝ)) +
        2 * (X ^ (1 + (1 + q) + (2 + (2 * q)) : ℝ) * Y ^ (0 + 0 + 0 : ℝ) * m ^ (0 + 0 + 0 : ℝ)) +
        2 * (X ^ (1 + (1 + q) + (-1 / 2 : ℝ) : ℝ) * Y ^ (0 + 0 + ((-2) + N) : ℝ) * m ^ (0 + 0 + 0 : ℝ)) +
        2 * (X ^ (1 + (-1 / 2 : ℝ) + (2 + (2 * q)) : ℝ) * Y ^ (0 + ((-1) + N) + 0 : ℝ) * m ^ (0 + 0 + 0 : ℝ)) +
        2 * (X ^ (1 + (-1 / 2 : ℝ) + (-1 / 2 : ℝ) : ℝ) * Y ^ (0 + ((-1) + N) + ((-2) + N) : ℝ) * m ^ (0 + 0 + 0 : ℝ)) := by
      simp only [sub_eq_add_neg, Real.rpow_add hX, Real.rpow_add hY, Real.rpow_add hm,
        Real.rpow_zero, Real.rpow_one, one_mul, mul_one]
      ring
    _ ≤ W + W + W + W + W + W + W + W + W + W + W + W + W + W + W + W + W + W + 2*W + 2*W + 2*W + 2*W := by
      exact (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add e0 e1) e2) e3) e4) e5) e6) e7) e8) e9) e10) e11) e12) e13) e14) e15) e16) e17) (mul_le_mul_of_nonneg_left e18 (by norm_num : (0 : ℝ) ≤ 2))) (mul_le_mul_of_nonneg_left e19 (by norm_num : (0 : ℝ) ≤ 2))) (mul_le_mul_of_nonneg_left e20 (by norm_num : (0 : ℝ) ≤ 2))) (mul_le_mul_of_nonneg_left e21 (by norm_num : (0 : ℝ) ≤ 2)))
    _ = 26 * W := by ring
    _ = _ := by dsimp [W]; ring

end CriticalCollapse.RiiOwnerC
