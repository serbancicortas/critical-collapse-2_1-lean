module

public import CriticalCollapse.Proofs.RiiOwnerC.MonomialComparison

@[expose] public section

namespace CriticalCollapse.RiiOwnerC

/-- Explicit monomial certificate for arXiv v1 L.1876. -/
private theorem radiusFourth_term_16 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    X ^ (0 + (2 + q) : ℝ) * Y ^ (((-1) + N) + ((-2) + N) : ℝ) * m ^ ((-1 / 2 : ℝ) + (-1 / 2 : ℝ) : ℝ) ≤ (1+K) ^ (4*N) * (X ^ (4*q+5) + X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) + Y ^ (N-3)) := by
  intro q
  let beta := (6*N-1)/(4*N^2)
  have hN0 : N ≠ 0 := by linarith
  have hz : 0 ≤ N-4 := by linarith
  have ht0 : 0 ≤ X ^ (4*q+5) := by positivity
  have ht1 : 0 ≤ X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) := by positivity
  have ht2 : 0 ≤ Y ^ (N-3) := by positivity
  have hb : (((-2) + N) : ℝ) ≤ (((-1) + N) + ((-2) + N) : ℝ) := by linarith only [hN]
  have he : 0 ≤ beta * ((((-1) + N) + ((-2) + N) : ℝ) - ((-2) + N)) + ((-1 / 2 : ℝ) + (-1 / 2 : ℝ) : ℝ) - (-1 / 2 : ℝ) := by
    have hid : beta * ((((-1) + N) + ((-2) + N) : ℝ) - ((-2) + N)) + ((-1 / 2 : ℝ) + (-1 / 2 : ℝ) : ℝ) - (-1 / 2 : ℝ) = (37 + (4 * ((N-4) ^ 2)) + (25 * (N-4))) / (4 * (N ^ 2)) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have ha : 0 ≤ (0 + (2 + q) : ℝ) + (beta * ((((-1) + N) + ((-2) + N) : ℝ) - ((-2) + N)) + ((-1 / 2 : ℝ) + (-1 / 2 : ℝ) : ℝ) - (-1 / 2 : ℝ)) - (2 + q) := by
    have hid : (0 + (2 + q) : ℝ) + (beta * ((((-1) + N) + ((-2) + N) : ℝ) - ((-2) + N)) + ((-1 / 2 : ℝ) + (-1 / 2 : ℝ) : ℝ) - (-1 / 2 : ℝ)) - (2 + q) = (37 + (4 * ((N-4) ^ 2)) + (25 * (N-4))) / (4 * (N ^ 2)) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have hh := monomial_le_common (a := (0 + (2 + q) : ℝ)) (b := (((-1) + N) + ((-2) + N) : ℝ)) (d := ((-1 / 2 : ℝ) + (-1 / 2 : ℝ) : ℝ))
    (A := (2 + q)) (B := ((-2) + N)) (D := (-1 / 2 : ℝ)) (L := 4*N)
    hX hX1 hY hm hmX hK hcurve hb he (by linarith only [ha]) (by linarith only [hN])
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  ring_nf at ht0 ht1 ht2 ⊢
  linarith only [ht0, ht1, ht2]

/-- Explicit monomial certificate for arXiv v1 L.1876. -/
private theorem radiusFourth_term_17 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    X ^ (0 + 0 : ℝ) * Y ^ (((-1) + N) + ((-3) + (2 * N)) : ℝ) * m ^ ((-1 / 2 : ℝ) + 0 : ℝ) ≤ (1+K) ^ (4*N) * (X ^ (4*q+5) + X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) + Y ^ (N-3)) := by
  intro q
  let beta := (6*N-1)/(4*N^2)
  have hN0 : N ≠ 0 := by linarith
  have hz : 0 ≤ N-4 := by linarith
  have ht0 : 0 ≤ X ^ (4*q+5) := by positivity
  have ht1 : 0 ≤ X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) := by positivity
  have ht2 : 0 ≤ Y ^ (N-3) := by positivity
  have hb : (((-3) + N) : ℝ) ≤ (((-1) + N) + ((-3) + (2 * N)) : ℝ) := by linarith only [hN]
  have he : 0 ≤ beta * ((((-1) + N) + ((-3) + (2 * N)) : ℝ) - ((-3) + N)) + ((-1 / 2 : ℝ) + 0 : ℝ) - 0 := by
    have hid : beta * ((((-1) + N) + ((-3) + (2 * N)) : ℝ) - ((-3) + N)) + ((-1 / 2 : ℝ) + 0 : ℝ) - 0 = (129 + (10 * ((N-4) ^ 2)) + (72 * (N-4))) / (4 * (N ^ 2)) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have ha : 0 ≤ (0 + 0 : ℝ) + (beta * ((((-1) + N) + ((-3) + (2 * N)) : ℝ) - ((-3) + N)) + ((-1 / 2 : ℝ) + 0 : ℝ) - 0) - 0 := by
    have hid : (0 + 0 : ℝ) + (beta * ((((-1) + N) + ((-3) + (2 * N)) : ℝ) - ((-3) + N)) + ((-1 / 2 : ℝ) + 0 : ℝ) - 0) - 0 = (129 + (10 * ((N-4) ^ 2)) + (72 * (N-4))) / (4 * (N ^ 2)) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have hh := monomial_le_common (a := (0 + 0 : ℝ)) (b := (((-1) + N) + ((-3) + (2 * N)) : ℝ)) (d := ((-1 / 2 : ℝ) + 0 : ℝ))
    (A := 0) (B := ((-3) + N)) (D := 0) (L := 4*N)
    hX hX1 hY hm hmX hK hcurve hb he (by linarith only [ha]) (by linarith only [hN])
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [Real.rpow_zero, one_mul, mul_one]
  ring_nf at ht0 ht1 ht2 ⊢
  linarith only [ht0, ht1, ht2]

/-- Explicit monomial certificate for arXiv v1 L.1876. -/
private theorem radiusFourth_term_18 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    X ^ ((3 + (2 * q)) + (1 + q) + (1 + q) : ℝ) * Y ^ (0 + 0 + 0 : ℝ) * m ^ (0 + 0 + 0 : ℝ) ≤ (1+K) ^ (4*N) * (X ^ (4*q+5) + X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) + Y ^ (N-3)) := by
  intro q
  let beta := (6*N-1)/(4*N^2)
  have hN0 : N ≠ 0 := by linarith
  have hz : 0 ≤ N-4 := by linarith
  have ht0 : 0 ≤ X ^ (4*q+5) := by positivity
  have ht1 : 0 ≤ X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) := by positivity
  have ht2 : 0 ≤ Y ^ (N-3) := by positivity
  have hb : (0 : ℝ) ≤ (0 + 0 + 0 : ℝ) := by linarith only [hN]
  have he : 0 ≤ beta * ((0 + 0 + 0 : ℝ) - 0) + (0 + 0 + 0 : ℝ) - 0 := by
    have hid : beta * ((0 + 0 + 0 : ℝ) - 0) + (0 + 0 + 0 : ℝ) - 0 = 0 / 1 := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have ha : 0 ≤ ((3 + (2 * q)) + (1 + q) + (1 + q) : ℝ) + (beta * ((0 + 0 + 0 : ℝ) - 0) + (0 + 0 + 0 : ℝ) - 0) - (5 + (4 * q)) := by
    have hid : ((3 + (2 * q)) + (1 + q) + (1 + q) : ℝ) + (beta * ((0 + 0 + 0 : ℝ) - 0) + (0 + 0 + 0 : ℝ) - 0) - (5 + (4 * q)) = 0 / 1 := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have hh := monomial_le_common (a := ((3 + (2 * q)) + (1 + q) + (1 + q) : ℝ)) (b := (0 + 0 + 0 : ℝ)) (d := (0 + 0 + 0 : ℝ))
    (A := (5 + (4 * q))) (B := 0) (D := 0) (L := 4*N)
    hX hX1 hY hm hmX hK hcurve hb he (by linarith only [ha]) (by linarith only [hN])
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [Real.rpow_zero, mul_one]
  ring_nf at ht0 ht1 ht2 ⊢
  linarith only [ht0, ht1, ht2]

/-- Explicit monomial certificate for arXiv v1 L.1876. -/
private theorem radiusFourth_term_19 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    X ^ ((3 + (2 * q)) + (1 + q) + (-1 / 2 : ℝ) : ℝ) * Y ^ (0 + 0 + ((-1) + N) : ℝ) * m ^ (0 + 0 + 0 : ℝ) ≤ (1+K) ^ (4*N) * (X ^ (4*q+5) + X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) + Y ^ (N-3)) := by
  intro q
  let beta := (6*N-1)/(4*N^2)
  have hN0 : N ≠ 0 := by linarith
  have hz : 0 ≤ N-4 := by linarith
  have ht0 : 0 ≤ X ^ (4*q+5) := by positivity
  have ht1 : 0 ≤ X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) := by positivity
  have ht2 : 0 ≤ Y ^ (N-3) := by positivity
  have hb : (((-2) + N) : ℝ) ≤ (0 + 0 + ((-1) + N) : ℝ) := by linarith only [hN]
  have he : 0 ≤ beta * ((0 + 0 + ((-1) + N) : ℝ) - ((-2) + N)) + (0 + 0 + 0 : ℝ) - (-1 / 2 : ℝ) := by
    have hid : beta * ((0 + 0 + ((-1) + N) : ℝ) - ((-2) + N)) + (0 + 0 + 0 : ℝ) - (-1 / 2 : ℝ) = (55 + (2 * ((N-4) ^ 2)) + (22 * (N-4))) / (4 * (N ^ 2)) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have ha : 0 ≤ ((3 + (2 * q)) + (1 + q) + (-1 / 2 : ℝ) : ℝ) + (beta * ((0 + 0 + ((-1) + N) : ℝ) - ((-2) + N)) + (0 + 0 + 0 : ℝ) - (-1 / 2 : ℝ)) - (2 + q) := by
    have hid : ((3 + (2 * q)) + (1 + q) + (-1 / 2 : ℝ) : ℝ) + (beta * ((0 + 0 + ((-1) + N) : ℝ) - ((-2) + N)) + (0 + 0 + 0 : ℝ) - (-1 / 2 : ℝ)) - (2 + q) = (263 + (16 * ((N-4) ^ 2)) + (130 * (N-4))) / (4 * (N ^ 2)) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have hh := monomial_le_common (a := ((3 + (2 * q)) + (1 + q) + (-1 / 2 : ℝ) : ℝ)) (b := (0 + 0 + ((-1) + N) : ℝ)) (d := (0 + 0 + 0 : ℝ))
    (A := (2 + q)) (B := ((-2) + N)) (D := (-1 / 2 : ℝ)) (L := 4*N)
    hX hX1 hY hm hmX hK hcurve hb he (by linarith only [ha]) (by linarith only [hN])
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  ring_nf at ht0 ht1 ht2 ⊢
  linarith only [ht0, ht1, ht2]

/-- Explicit monomial certificate for arXiv v1 L.1876. -/
private theorem radiusFourth_term_20 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    X ^ ((3 + (2 * q)) + (-1 / 2 : ℝ) + (1 + q) : ℝ) * Y ^ (0 + ((-1) + N) + 0 : ℝ) * m ^ (0 + 0 + 0 : ℝ) ≤ (1+K) ^ (4*N) * (X ^ (4*q+5) + X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) + Y ^ (N-3)) := by
  intro q
  let beta := (6*N-1)/(4*N^2)
  have hN0 : N ≠ 0 := by linarith
  have hz : 0 ≤ N-4 := by linarith
  have ht0 : 0 ≤ X ^ (4*q+5) := by positivity
  have ht1 : 0 ≤ X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) := by positivity
  have ht2 : 0 ≤ Y ^ (N-3) := by positivity
  have hb : (((-2) + N) : ℝ) ≤ (0 + ((-1) + N) + 0 : ℝ) := by linarith only [hN]
  have he : 0 ≤ beta * ((0 + ((-1) + N) + 0 : ℝ) - ((-2) + N)) + (0 + 0 + 0 : ℝ) - (-1 / 2 : ℝ) := by
    have hid : beta * ((0 + ((-1) + N) + 0 : ℝ) - ((-2) + N)) + (0 + 0 + 0 : ℝ) - (-1 / 2 : ℝ) = (55 + (2 * ((N-4) ^ 2)) + (22 * (N-4))) / (4 * (N ^ 2)) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have ha : 0 ≤ ((3 + (2 * q)) + (-1 / 2 : ℝ) + (1 + q) : ℝ) + (beta * ((0 + ((-1) + N) + 0 : ℝ) - ((-2) + N)) + (0 + 0 + 0 : ℝ) - (-1 / 2 : ℝ)) - (2 + q) := by
    have hid : ((3 + (2 * q)) + (-1 / 2 : ℝ) + (1 + q) : ℝ) + (beta * ((0 + ((-1) + N) + 0 : ℝ) - ((-2) + N)) + (0 + 0 + 0 : ℝ) - (-1 / 2 : ℝ)) - (2 + q) = (263 + (16 * ((N-4) ^ 2)) + (130 * (N-4))) / (4 * (N ^ 2)) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have hh := monomial_le_common (a := ((3 + (2 * q)) + (-1 / 2 : ℝ) + (1 + q) : ℝ)) (b := (0 + ((-1) + N) + 0 : ℝ)) (d := (0 + 0 + 0 : ℝ))
    (A := (2 + q)) (B := ((-2) + N)) (D := (-1 / 2 : ℝ)) (L := 4*N)
    hX hX1 hY hm hmX hK hcurve hb he (by linarith only [ha]) (by linarith only [hN])
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  ring_nf at ht0 ht1 ht2 ⊢
  linarith only [ht0, ht1, ht2]

/-- Explicit monomial certificate for arXiv v1 L.1876. -/
private theorem radiusFourth_term_21 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    X ^ ((3 + (2 * q)) + (-1 / 2 : ℝ) + (-1 / 2 : ℝ) : ℝ) * Y ^ (0 + ((-1) + N) + ((-1) + N) : ℝ) * m ^ (0 + 0 + 0 : ℝ) ≤ (1+K) ^ (4*N) * (X ^ (4*q+5) + X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) + Y ^ (N-3)) := by
  intro q
  let beta := (6*N-1)/(4*N^2)
  have hN0 : N ≠ 0 := by linarith
  have hz : 0 ≤ N-4 := by linarith
  have ht0 : 0 ≤ X ^ (4*q+5) := by positivity
  have ht1 : 0 ≤ X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) := by positivity
  have ht2 : 0 ≤ Y ^ (N-3) := by positivity
  have hb : (((-2) + N) : ℝ) ≤ (0 + ((-1) + N) + ((-1) + N) : ℝ) := by linarith only [hN]
  have he : 0 ≤ beta * ((0 + ((-1) + N) + ((-1) + N) : ℝ) - ((-2) + N)) + (0 + 0 + 0 : ℝ) - (-1 / 2 : ℝ) := by
    have hid : beta * ((0 + ((-1) + N) + ((-1) + N) : ℝ) - ((-2) + N)) + (0 + 0 + 0 : ℝ) - (-1 / 2 : ℝ) = (31 + (8 * (N-4))) / (4 * N) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have ha : 0 ≤ ((3 + (2 * q)) + (-1 / 2 : ℝ) + (-1 / 2 : ℝ) : ℝ) + (beta * ((0 + ((-1) + N) + ((-1) + N) : ℝ) - ((-2) + N)) + (0 + 0 + 0 : ℝ) - (-1 / 2 : ℝ)) - (2 + q) := by
    have hid : ((3 + (2 * q)) + (-1 / 2 : ℝ) + (-1 / 2 : ℝ) : ℝ) + (beta * ((0 + ((-1) + N) + ((-1) + N) : ℝ) - ((-2) + N)) + (0 + 0 + 0 : ℝ) - (-1 / 2 : ℝ)) - (2 + q) = (45 + (12 * (N-4))) / (4 * N) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have hh := monomial_le_common (a := ((3 + (2 * q)) + (-1 / 2 : ℝ) + (-1 / 2 : ℝ) : ℝ)) (b := (0 + ((-1) + N) + ((-1) + N) : ℝ)) (d := (0 + 0 + 0 : ℝ))
    (A := (2 + q)) (B := ((-2) + N)) (D := (-1 / 2 : ℝ)) (L := 4*N)
    hX hX1 hY hm hmX hK hcurve hb he (by linarith only [ha]) (by linarith only [hN])
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  ring_nf at ht0 ht1 ht2 ⊢
  linarith only [ht0, ht1, ht2]

/-- Explicit monomial certificate for arXiv v1 L.1876. -/
private theorem radiusFourth_term_22 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    X ^ ((2 + q) + (1 + q) + (1 + q) : ℝ) * Y ^ (((-1) + N) + 0 + 0 : ℝ) * m ^ ((-1 / 2 : ℝ) + 0 + 0 : ℝ) ≤ (1+K) ^ (4*N) * (X ^ (4*q+5) + X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) + Y ^ (N-3)) := by
  intro q
  let beta := (6*N-1)/(4*N^2)
  have hN0 : N ≠ 0 := by linarith
  have hz : 0 ≤ N-4 := by linarith
  have ht0 : 0 ≤ X ^ (4*q+5) := by positivity
  have ht1 : 0 ≤ X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) := by positivity
  have ht2 : 0 ≤ Y ^ (N-3) := by positivity
  have hb : (((-2) + N) : ℝ) ≤ (((-1) + N) + 0 + 0 : ℝ) := by linarith only [hN]
  have he : 0 ≤ beta * ((((-1) + N) + 0 + 0 : ℝ) - ((-2) + N)) + ((-1 / 2 : ℝ) + 0 + 0 : ℝ) - (-1 / 2 : ℝ) := by
    have hid : beta * ((((-1) + N) + 0 + 0 : ℝ) - ((-2) + N)) + ((-1 / 2 : ℝ) + 0 + 0 : ℝ) - (-1 / 2 : ℝ) = (23 + (6 * (N-4))) / (4 * (N ^ 2)) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have ha : 0 ≤ ((2 + q) + (1 + q) + (1 + q) : ℝ) + (beta * ((((-1) + N) + 0 + 0 : ℝ) - ((-2) + N)) + ((-1 / 2 : ℝ) + 0 + 0 : ℝ) - (-1 / 2 : ℝ)) - (2 + q) := by
    have hid : ((2 + q) + (1 + q) + (1 + q) : ℝ) + (beta * ((((-1) + N) + 0 + 0 : ℝ) - ((-2) + N)) + ((-1 / 2 : ℝ) + 0 + 0 : ℝ) - (-1 / 2 : ℝ)) - (2 + q) = (263 + (16 * ((N-4) ^ 2)) + (130 * (N-4))) / (4 * (N ^ 2)) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have hh := monomial_le_common (a := ((2 + q) + (1 + q) + (1 + q) : ℝ)) (b := (((-1) + N) + 0 + 0 : ℝ)) (d := ((-1 / 2 : ℝ) + 0 + 0 : ℝ))
    (A := (2 + q)) (B := ((-2) + N)) (D := (-1 / 2 : ℝ)) (L := 4*N)
    hX hX1 hY hm hmX hK hcurve hb he (by linarith only [ha]) (by linarith only [hN])
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  ring_nf at ht0 ht1 ht2 ⊢
  linarith only [ht0, ht1, ht2]

/-- Explicit monomial certificate for arXiv v1 L.1876. -/
private theorem radiusFourth_term_23 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    X ^ ((2 + q) + (1 + q) + (-1 / 2 : ℝ) : ℝ) * Y ^ (((-1) + N) + 0 + ((-1) + N) : ℝ) * m ^ ((-1 / 2 : ℝ) + 0 + 0 : ℝ) ≤ (1+K) ^ (4*N) * (X ^ (4*q+5) + X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) + Y ^ (N-3)) := by
  intro q
  let beta := (6*N-1)/(4*N^2)
  have hN0 : N ≠ 0 := by linarith
  have hz : 0 ≤ N-4 := by linarith
  have ht0 : 0 ≤ X ^ (4*q+5) := by positivity
  have ht1 : 0 ≤ X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) := by positivity
  have ht2 : 0 ≤ Y ^ (N-3) := by positivity
  have hb : (((-2) + N) : ℝ) ≤ (((-1) + N) + 0 + ((-1) + N) : ℝ) := by linarith only [hN]
  have he : 0 ≤ beta * ((((-1) + N) + 0 + ((-1) + N) : ℝ) - ((-2) + N)) + ((-1 / 2 : ℝ) + 0 + 0 : ℝ) - (-1 / 2 : ℝ) := by
    have hid : beta * ((((-1) + N) + 0 + ((-1) + N) : ℝ) - ((-2) + N)) + ((-1 / 2 : ℝ) + 0 + 0 : ℝ) - (-1 / 2 : ℝ) = (23 + (6 * (N-4))) / (4 * N) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have ha : 0 ≤ ((2 + q) + (1 + q) + (-1 / 2 : ℝ) : ℝ) + (beta * ((((-1) + N) + 0 + ((-1) + N) : ℝ) - ((-2) + N)) + ((-1 / 2 : ℝ) + 0 + 0 : ℝ) - (-1 / 2 : ℝ)) - (2 + q) := by
    have hid : ((2 + q) + (1 + q) + (-1 / 2 : ℝ) : ℝ) + (beta * ((((-1) + N) + 0 + ((-1) + N) : ℝ) - ((-2) + N)) + ((-1 / 2 : ℝ) + 0 + 0 : ℝ) - (-1 / 2 : ℝ)) - (2 + q) = (45 + (12 * (N-4))) / (4 * N) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have hh := monomial_le_common (a := ((2 + q) + (1 + q) + (-1 / 2 : ℝ) : ℝ)) (b := (((-1) + N) + 0 + ((-1) + N) : ℝ)) (d := ((-1 / 2 : ℝ) + 0 + 0 : ℝ))
    (A := (2 + q)) (B := ((-2) + N)) (D := (-1 / 2 : ℝ)) (L := 4*N)
    hX hX1 hY hm hmX hK hcurve hb he (by linarith only [ha]) (by linarith only [hN])
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  ring_nf at ht0 ht1 ht2 ⊢
  linarith only [ht0, ht1, ht2]

/-- Explicit monomial certificate for arXiv v1 L.1876. -/
private theorem radiusFourth_term_24 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    X ^ ((2 + q) + (-1 / 2 : ℝ) + (1 + q) : ℝ) * Y ^ (((-1) + N) + ((-1) + N) + 0 : ℝ) * m ^ ((-1 / 2 : ℝ) + 0 + 0 : ℝ) ≤ (1+K) ^ (4*N) * (X ^ (4*q+5) + X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) + Y ^ (N-3)) := by
  intro q
  let beta := (6*N-1)/(4*N^2)
  have hN0 : N ≠ 0 := by linarith
  have hz : 0 ≤ N-4 := by linarith
  have ht0 : 0 ≤ X ^ (4*q+5) := by positivity
  have ht1 : 0 ≤ X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) := by positivity
  have ht2 : 0 ≤ Y ^ (N-3) := by positivity
  have hb : (((-2) + N) : ℝ) ≤ (((-1) + N) + ((-1) + N) + 0 : ℝ) := by linarith only [hN]
  have he : 0 ≤ beta * ((((-1) + N) + ((-1) + N) + 0 : ℝ) - ((-2) + N)) + ((-1 / 2 : ℝ) + 0 + 0 : ℝ) - (-1 / 2 : ℝ) := by
    have hid : beta * ((((-1) + N) + ((-1) + N) + 0 : ℝ) - ((-2) + N)) + ((-1 / 2 : ℝ) + 0 + 0 : ℝ) - (-1 / 2 : ℝ) = (23 + (6 * (N-4))) / (4 * N) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have ha : 0 ≤ ((2 + q) + (-1 / 2 : ℝ) + (1 + q) : ℝ) + (beta * ((((-1) + N) + ((-1) + N) + 0 : ℝ) - ((-2) + N)) + ((-1 / 2 : ℝ) + 0 + 0 : ℝ) - (-1 / 2 : ℝ)) - (2 + q) := by
    have hid : ((2 + q) + (-1 / 2 : ℝ) + (1 + q) : ℝ) + (beta * ((((-1) + N) + ((-1) + N) + 0 : ℝ) - ((-2) + N)) + ((-1 / 2 : ℝ) + 0 + 0 : ℝ) - (-1 / 2 : ℝ)) - (2 + q) = (45 + (12 * (N-4))) / (4 * N) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have hh := monomial_le_common (a := ((2 + q) + (-1 / 2 : ℝ) + (1 + q) : ℝ)) (b := (((-1) + N) + ((-1) + N) + 0 : ℝ)) (d := ((-1 / 2 : ℝ) + 0 + 0 : ℝ))
    (A := (2 + q)) (B := ((-2) + N)) (D := (-1 / 2 : ℝ)) (L := 4*N)
    hX hX1 hY hm hmX hK hcurve hb he (by linarith only [ha]) (by linarith only [hN])
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  ring_nf at ht0 ht1 ht2 ⊢
  linarith only [ht0, ht1, ht2]

/-- Explicit monomial certificate for arXiv v1 L.1876. -/
private theorem radiusFourth_term_25 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    X ^ ((2 + q) + (-1 / 2 : ℝ) + (-1 / 2 : ℝ) : ℝ) * Y ^ (((-1) + N) + ((-1) + N) + ((-1) + N) : ℝ) * m ^ ((-1 / 2 : ℝ) + 0 + 0 : ℝ) ≤ (1+K) ^ (4*N) * (X ^ (4*q+5) + X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) + Y ^ (N-3)) := by
  intro q
  let beta := (6*N-1)/(4*N^2)
  have hN0 : N ≠ 0 := by linarith
  have hz : 0 ≤ N-4 := by linarith
  have ht0 : 0 ≤ X ^ (4*q+5) := by positivity
  have ht1 : 0 ≤ X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) := by positivity
  have ht2 : 0 ≤ Y ^ (N-3) := by positivity
  have hb : (((-2) + N) : ℝ) ≤ (((-1) + N) + ((-1) + N) + ((-1) + N) : ℝ) := by linarith only [hN]
  have he : 0 ≤ beta * ((((-1) + N) + ((-1) + N) + ((-1) + N) : ℝ) - ((-2) + N)) + ((-1 / 2 : ℝ) + 0 + 0 : ℝ) - (-1 / 2 : ℝ) := by
    have hid : beta * ((((-1) + N) + ((-1) + N) + ((-1) + N) : ℝ) - ((-2) + N)) + ((-1 / 2 : ℝ) + 0 + 0 : ℝ) - (-1 / 2 : ℝ) = (161 + (12 * ((N-4) ^ 2)) + (88 * (N-4))) / (4 * (N ^ 2)) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have ha : 0 ≤ ((2 + q) + (-1 / 2 : ℝ) + (-1 / 2 : ℝ) : ℝ) + (beta * ((((-1) + N) + ((-1) + N) + ((-1) + N) : ℝ) - ((-2) + N)) + ((-1 / 2 : ℝ) + 0 + 0 : ℝ) - (-1 / 2 : ℝ)) - (2 + q) := by
    have hid : ((2 + q) + (-1 / 2 : ℝ) + (-1 / 2 : ℝ) : ℝ) + (beta * ((((-1) + N) + ((-1) + N) + ((-1) + N) : ℝ) - ((-2) + N)) + ((-1 / 2 : ℝ) + 0 + 0 : ℝ) - (-1 / 2 : ℝ)) - (2 + q) = (97 + (8 * ((N-4) ^ 2)) + (56 * (N-4))) / (4 * (N ^ 2)) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have hh := monomial_le_common (a := ((2 + q) + (-1 / 2 : ℝ) + (-1 / 2 : ℝ) : ℝ)) (b := (((-1) + N) + ((-1) + N) + ((-1) + N) : ℝ)) (d := ((-1 / 2 : ℝ) + 0 + 0 : ℝ))
    (A := (2 + q)) (B := ((-2) + N)) (D := (-1 / 2 : ℝ)) (L := 4*N)
    hX hX1 hY hm hmX hK hcurve hb he (by linarith only [ha]) (by linarith only [hN])
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  ring_nf at ht0 ht1 ht2 ⊢
  linarith only [ht0, ht1, ht2]

/-- Explicit monomial certificate for arXiv v1 L.1876. -/
private theorem radiusFourth_term_26 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    X ^ (0 + (1 + q) + (1 + q) : ℝ) * Y ^ (((-2) + (2 * N)) + 0 + 0 : ℝ) * m ^ (0 + 0 + 0 : ℝ) ≤ (1+K) ^ (4*N) * (X ^ (4*q+5) + X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) + Y ^ (N-3)) := by
  intro q
  let beta := (6*N-1)/(4*N^2)
  have hN0 : N ≠ 0 := by linarith
  have hz : 0 ≤ N-4 := by linarith
  have ht0 : 0 ≤ X ^ (4*q+5) := by positivity
  have ht1 : 0 ≤ X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) := by positivity
  have ht2 : 0 ≤ Y ^ (N-3) := by positivity
  have hb : (((-2) + N) : ℝ) ≤ (((-2) + (2 * N)) + 0 + 0 : ℝ) := by linarith only [hN]
  have he : 0 ≤ beta * ((((-2) + (2 * N)) + 0 + 0 : ℝ) - ((-2) + N)) + (0 + 0 + 0 : ℝ) - (-1 / 2 : ℝ) := by
    have hid : beta * ((((-2) + (2 * N)) + 0 + 0 : ℝ) - ((-2) + N)) + (0 + 0 + 0 : ℝ) - (-1 / 2 : ℝ) = (31 + (8 * (N-4))) / (4 * N) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have ha : 0 ≤ (0 + (1 + q) + (1 + q) : ℝ) + (beta * ((((-2) + (2 * N)) + 0 + 0 : ℝ) - ((-2) + N)) + (0 + 0 + 0 : ℝ) - (-1 / 2 : ℝ)) - (2 + q) := by
    have hid : (0 + (1 + q) + (1 + q) : ℝ) + (beta * ((((-2) + (2 * N)) + 0 + 0 : ℝ) - ((-2) + N)) + (0 + 0 + 0 : ℝ) - (-1 / 2 : ℝ)) - (2 + q) = (45 + (12 * (N-4))) / (4 * N) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have hh := monomial_le_common (a := (0 + (1 + q) + (1 + q) : ℝ)) (b := (((-2) + (2 * N)) + 0 + 0 : ℝ)) (d := (0 + 0 + 0 : ℝ))
    (A := (2 + q)) (B := ((-2) + N)) (D := (-1 / 2 : ℝ)) (L := 4*N)
    hX hX1 hY hm hmX hK hcurve hb he (by linarith only [ha]) (by linarith only [hN])
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  ring_nf at ht0 ht1 ht2 ⊢
  linarith only [ht0, ht1, ht2]

/-- Explicit monomial certificate for arXiv v1 L.1876. -/
private theorem radiusFourth_term_27 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    X ^ (0 + (1 + q) + (-1 / 2 : ℝ) : ℝ) * Y ^ (((-2) + (2 * N)) + 0 + ((-1) + N) : ℝ) * m ^ (0 + 0 + 0 : ℝ) ≤ (1+K) ^ (4*N) * (X ^ (4*q+5) + X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) + Y ^ (N-3)) := by
  intro q
  let beta := (6*N-1)/(4*N^2)
  have hN0 : N ≠ 0 := by linarith
  have hz : 0 ≤ N-4 := by linarith
  have ht0 : 0 ≤ X ^ (4*q+5) := by positivity
  have ht1 : 0 ≤ X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) := by positivity
  have ht2 : 0 ≤ Y ^ (N-3) := by positivity
  have hb : (((-2) + N) : ℝ) ≤ (((-2) + (2 * N)) + 0 + ((-1) + N) : ℝ) := by linarith only [hN]
  have he : 0 ≤ beta * ((((-2) + (2 * N)) + 0 + ((-1) + N) : ℝ) - ((-2) + N)) + (0 + 0 + 0 : ℝ) - (-1 / 2 : ℝ) := by
    have hid : beta * ((((-2) + (2 * N)) + 0 + ((-1) + N) : ℝ) - ((-2) + N)) + (0 + 0 + 0 : ℝ) - (-1 / 2 : ℝ) = (193 + (14 * ((N-4) ^ 2)) + (104 * (N-4))) / (4 * (N ^ 2)) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have ha : 0 ≤ (0 + (1 + q) + (-1 / 2 : ℝ) : ℝ) + (beta * ((((-2) + (2 * N)) + 0 + ((-1) + N) : ℝ) - ((-2) + N)) + (0 + 0 + 0 : ℝ) - (-1 / 2 : ℝ)) - (2 + q) := by
    have hid : (0 + (1 + q) + (-1 / 2 : ℝ) : ℝ) + (beta * ((((-2) + (2 * N)) + 0 + ((-1) + N) : ℝ) - ((-2) + N)) + (0 + 0 + 0 : ℝ) - (-1 / 2 : ℝ)) - (2 + q) = (97 + (8 * ((N-4) ^ 2)) + (56 * (N-4))) / (4 * (N ^ 2)) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have hh := monomial_le_common (a := (0 + (1 + q) + (-1 / 2 : ℝ) : ℝ)) (b := (((-2) + (2 * N)) + 0 + ((-1) + N) : ℝ)) (d := (0 + 0 + 0 : ℝ))
    (A := (2 + q)) (B := ((-2) + N)) (D := (-1 / 2 : ℝ)) (L := 4*N)
    hX hX1 hY hm hmX hK hcurve hb he (by linarith only [ha]) (by linarith only [hN])
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  ring_nf at ht0 ht1 ht2 ⊢
  linarith only [ht0, ht1, ht2]

/-- Explicit monomial certificate for arXiv v1 L.1876. -/
private theorem radiusFourth_term_28 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    X ^ (0 + (-1 / 2 : ℝ) + (1 + q) : ℝ) * Y ^ (((-2) + (2 * N)) + ((-1) + N) + 0 : ℝ) * m ^ (0 + 0 + 0 : ℝ) ≤ (1+K) ^ (4*N) * (X ^ (4*q+5) + X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) + Y ^ (N-3)) := by
  intro q
  let beta := (6*N-1)/(4*N^2)
  have hN0 : N ≠ 0 := by linarith
  have hz : 0 ≤ N-4 := by linarith
  have ht0 : 0 ≤ X ^ (4*q+5) := by positivity
  have ht1 : 0 ≤ X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) := by positivity
  have ht2 : 0 ≤ Y ^ (N-3) := by positivity
  have hb : (((-2) + N) : ℝ) ≤ (((-2) + (2 * N)) + ((-1) + N) + 0 : ℝ) := by linarith only [hN]
  have he : 0 ≤ beta * ((((-2) + (2 * N)) + ((-1) + N) + 0 : ℝ) - ((-2) + N)) + (0 + 0 + 0 : ℝ) - (-1 / 2 : ℝ) := by
    have hid : beta * ((((-2) + (2 * N)) + ((-1) + N) + 0 : ℝ) - ((-2) + N)) + (0 + 0 + 0 : ℝ) - (-1 / 2 : ℝ) = (193 + (14 * ((N-4) ^ 2)) + (104 * (N-4))) / (4 * (N ^ 2)) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have ha : 0 ≤ (0 + (-1 / 2 : ℝ) + (1 + q) : ℝ) + (beta * ((((-2) + (2 * N)) + ((-1) + N) + 0 : ℝ) - ((-2) + N)) + (0 + 0 + 0 : ℝ) - (-1 / 2 : ℝ)) - (2 + q) := by
    have hid : (0 + (-1 / 2 : ℝ) + (1 + q) : ℝ) + (beta * ((((-2) + (2 * N)) + ((-1) + N) + 0 : ℝ) - ((-2) + N)) + (0 + 0 + 0 : ℝ) - (-1 / 2 : ℝ)) - (2 + q) = (97 + (8 * ((N-4) ^ 2)) + (56 * (N-4))) / (4 * (N ^ 2)) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have hh := monomial_le_common (a := (0 + (-1 / 2 : ℝ) + (1 + q) : ℝ)) (b := (((-2) + (2 * N)) + ((-1) + N) + 0 : ℝ)) (d := (0 + 0 + 0 : ℝ))
    (A := (2 + q)) (B := ((-2) + N)) (D := (-1 / 2 : ℝ)) (L := 4*N)
    hX hX1 hY hm hmX hK hcurve hb he (by linarith only [ha]) (by linarith only [hN])
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  ring_nf at ht0 ht1 ht2 ⊢
  linarith only [ht0, ht1, ht2]

/-- Explicit monomial certificate for arXiv v1 L.1876. -/
private theorem radiusFourth_term_29 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    X ^ (0 + (-1 / 2 : ℝ) + (-1 / 2 : ℝ) : ℝ) * Y ^ (((-2) + (2 * N)) + ((-1) + N) + ((-1) + N) : ℝ) * m ^ (0 + 0 + 0 : ℝ) ≤ (1+K) ^ (4*N) * (X ^ (4*q+5) + X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) + Y ^ (N-3)) := by
  intro q
  let beta := (6*N-1)/(4*N^2)
  have hN0 : N ≠ 0 := by linarith
  have hz : 0 ≤ N-4 := by linarith
  have ht0 : 0 ≤ X ^ (4*q+5) := by positivity
  have ht1 : 0 ≤ X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) := by positivity
  have ht2 : 0 ≤ Y ^ (N-3) := by positivity
  have hb : (((-2) + N) : ℝ) ≤ (((-2) + (2 * N)) + ((-1) + N) + ((-1) + N) : ℝ) := by linarith only [hN]
  have he : 0 ≤ beta * ((((-2) + (2 * N)) + ((-1) + N) + ((-1) + N) : ℝ) - ((-2) + N)) + (0 + 0 + 0 : ℝ) - (-1 / 2 : ℝ) := by
    have hid : beta * ((((-2) + (2 * N)) + ((-1) + N) + ((-1) + N) : ℝ) - ((-2) + N)) + (0 + 0 + 0 : ℝ) - (-1 / 2 : ℝ) = (262 + (20 * ((N-4) ^ 2)) + (145 * (N-4))) / (4 * (N ^ 2)) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have ha : 0 ≤ (0 + (-1 / 2 : ℝ) + (-1 / 2 : ℝ) : ℝ) + (beta * ((((-2) + (2 * N)) + ((-1) + N) + ((-1) + N) : ℝ) - ((-2) + N)) + (0 + 0 + 0 : ℝ) - (-1 / 2 : ℝ)) - (2 + q) := by
    have hid : (0 + (-1 / 2 : ℝ) + (-1 / 2 : ℝ) : ℝ) + (beta * ((((-2) + (2 * N)) + ((-1) + N) + ((-1) + N) : ℝ) - ((-2) + N)) + (0 + 0 + 0 : ℝ) - (-1 / 2 : ℝ)) - (2 + q) = (14 + (4 * ((N-4) ^ 2)) + (19 * (N-4))) / (4 * (N ^ 2)) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have hh := monomial_le_common (a := (0 + (-1 / 2 : ℝ) + (-1 / 2 : ℝ) : ℝ)) (b := (((-2) + (2 * N)) + ((-1) + N) + ((-1) + N) : ℝ)) (d := (0 + 0 + 0 : ℝ))
    (A := (2 + q)) (B := ((-2) + N)) (D := (-1 / 2 : ℝ)) (L := 4*N)
    hX hX1 hY hm hmX hK hcurve hb he (by linarith only [ha]) (by linarith only [hN])
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  ring_nf at ht0 ht1 ht2 ⊢
  linarith only [ht0, ht1, ht2]

/-- Explicit monomial certificate for arXiv v1 L.1876. -/
private theorem radiusFourth_term_30 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    X ^ ((2 + q) + (1 + q) + (2 + (2 * q)) : ℝ) * Y ^ (0 + 0 + 0 : ℝ) * m ^ (0 + 0 + 0 : ℝ) ≤ (1+K) ^ (4*N) * (X ^ (4*q+5) + X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) + Y ^ (N-3)) := by
  intro q
  let beta := (6*N-1)/(4*N^2)
  have hN0 : N ≠ 0 := by linarith
  have hz : 0 ≤ N-4 := by linarith
  have ht0 : 0 ≤ X ^ (4*q+5) := by positivity
  have ht1 : 0 ≤ X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) := by positivity
  have ht2 : 0 ≤ Y ^ (N-3) := by positivity
  have hb : (0 : ℝ) ≤ (0 + 0 + 0 : ℝ) := by linarith only [hN]
  have he : 0 ≤ beta * ((0 + 0 + 0 : ℝ) - 0) + (0 + 0 + 0 : ℝ) - 0 := by
    have hid : beta * ((0 + 0 + 0 : ℝ) - 0) + (0 + 0 + 0 : ℝ) - 0 = 0 / 1 := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have ha : 0 ≤ ((2 + q) + (1 + q) + (2 + (2 * q)) : ℝ) + (beta * ((0 + 0 + 0 : ℝ) - 0) + (0 + 0 + 0 : ℝ) - 0) - (5 + (4 * q)) := by
    have hid : ((2 + q) + (1 + q) + (2 + (2 * q)) : ℝ) + (beta * ((0 + 0 + 0 : ℝ) - 0) + (0 + 0 + 0 : ℝ) - 0) - (5 + (4 * q)) = 0 / 1 := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have hh := monomial_le_common (a := ((2 + q) + (1 + q) + (2 + (2 * q)) : ℝ)) (b := (0 + 0 + 0 : ℝ)) (d := (0 + 0 + 0 : ℝ))
    (A := (5 + (4 * q))) (B := 0) (D := 0) (L := 4*N)
    hX hX1 hY hm hmX hK hcurve hb he (by linarith only [ha]) (by linarith only [hN])
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [Real.rpow_zero, mul_one]
  ring_nf at ht0 ht1 ht2 ⊢
  linarith only [ht0, ht1, ht2]

/-- Explicit monomial certificate for arXiv v1 L.1876. -/
private theorem radiusFourth_term_31 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    X ^ ((2 + q) + (1 + q) + (-1 / 2 : ℝ) : ℝ) * Y ^ (0 + 0 + ((-2) + N) : ℝ) * m ^ (0 + 0 + 0 : ℝ) ≤ (1+K) ^ (4*N) * (X ^ (4*q+5) + X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) + Y ^ (N-3)) := by
  intro q
  let beta := (6*N-1)/(4*N^2)
  have hN0 : N ≠ 0 := by linarith
  have hz : 0 ≤ N-4 := by linarith
  have ht0 : 0 ≤ X ^ (4*q+5) := by positivity
  have ht1 : 0 ≤ X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) := by positivity
  have ht2 : 0 ≤ Y ^ (N-3) := by positivity
  have hb : (((-2) + N) : ℝ) ≤ (0 + 0 + ((-2) + N) : ℝ) := by linarith only [hN]
  have he : 0 ≤ beta * ((0 + 0 + ((-2) + N) : ℝ) - ((-2) + N)) + (0 + 0 + 0 : ℝ) - (-1 / 2 : ℝ) := by
    have hid : beta * ((0 + 0 + ((-2) + N) : ℝ) - ((-2) + N)) + (0 + 0 + 0 : ℝ) - (-1 / 2 : ℝ) = 1 / 2 := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have ha : 0 ≤ ((2 + q) + (1 + q) + (-1 / 2 : ℝ) : ℝ) + (beta * ((0 + 0 + ((-2) + N) : ℝ) - ((-2) + N)) + (0 + 0 + 0 : ℝ) - (-1 / 2 : ℝ)) - (2 + q) := by
    have hid : ((2 + q) + (1 + q) + (-1 / 2 : ℝ) : ℝ) + (beta * ((0 + 0 + ((-2) + N) : ℝ) - ((-2) + N)) + (0 + 0 + 0 : ℝ) - (-1 / 2 : ℝ)) - (2 + q) = (15 + (4 * (N-4))) / (2 * N) := by
      dsimp [beta, q]
      field_simp
      ring
    rw [hid]
    positivity
  have hh := monomial_le_common (a := ((2 + q) + (1 + q) + (-1 / 2 : ℝ) : ℝ)) (b := (0 + 0 + ((-2) + N) : ℝ)) (d := (0 + 0 + 0 : ℝ))
    (A := (2 + q)) (B := ((-2) + N)) (D := (-1 / 2 : ℝ)) (L := 4*N)
    hX hX1 hY hm hmX hK hcurve hb he (by linarith only [ha]) (by linarith only [hN])
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  ring_nf at ht0 ht1 ht2 ⊢
  linarith only [ht0, ht1, ht2]

/-- Finite source monomial comparisons for #dV4-r (arXiv v1 L.1876). -/
theorem radiusFourth_weight_termsB (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    (X ^ (0 + (2 + q) : ℝ) * Y ^ (((-1) + N) + ((-2) + N) : ℝ) * m ^ ((-1 / 2 : ℝ) + (-1 / 2 : ℝ) : ℝ) ≤ (1+K) ^ (4*N) * (X ^ (4*q+5) + X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) + Y ^ (N-3))) ∧
    (X ^ (0 + 0 : ℝ) * Y ^ (((-1) + N) + ((-3) + (2 * N)) : ℝ) * m ^ ((-1 / 2 : ℝ) + 0 : ℝ) ≤ (1+K) ^ (4*N) * (X ^ (4*q+5) + X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) + Y ^ (N-3))) ∧
    (X ^ ((3 + (2 * q)) + (1 + q) + (1 + q) : ℝ) * Y ^ (0 + 0 + 0 : ℝ) * m ^ (0 + 0 + 0 : ℝ) ≤ (1+K) ^ (4*N) * (X ^ (4*q+5) + X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) + Y ^ (N-3))) ∧
    (X ^ ((3 + (2 * q)) + (1 + q) + (-1 / 2 : ℝ) : ℝ) * Y ^ (0 + 0 + ((-1) + N) : ℝ) * m ^ (0 + 0 + 0 : ℝ) ≤ (1+K) ^ (4*N) * (X ^ (4*q+5) + X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) + Y ^ (N-3))) ∧
    (X ^ ((3 + (2 * q)) + (-1 / 2 : ℝ) + (1 + q) : ℝ) * Y ^ (0 + ((-1) + N) + 0 : ℝ) * m ^ (0 + 0 + 0 : ℝ) ≤ (1+K) ^ (4*N) * (X ^ (4*q+5) + X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) + Y ^ (N-3))) ∧
    (X ^ ((3 + (2 * q)) + (-1 / 2 : ℝ) + (-1 / 2 : ℝ) : ℝ) * Y ^ (0 + ((-1) + N) + ((-1) + N) : ℝ) * m ^ (0 + 0 + 0 : ℝ) ≤ (1+K) ^ (4*N) * (X ^ (4*q+5) + X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) + Y ^ (N-3))) ∧
    (X ^ ((2 + q) + (1 + q) + (1 + q) : ℝ) * Y ^ (((-1) + N) + 0 + 0 : ℝ) * m ^ ((-1 / 2 : ℝ) + 0 + 0 : ℝ) ≤ (1+K) ^ (4*N) * (X ^ (4*q+5) + X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) + Y ^ (N-3))) ∧
    (X ^ ((2 + q) + (1 + q) + (-1 / 2 : ℝ) : ℝ) * Y ^ (((-1) + N) + 0 + ((-1) + N) : ℝ) * m ^ ((-1 / 2 : ℝ) + 0 + 0 : ℝ) ≤ (1+K) ^ (4*N) * (X ^ (4*q+5) + X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) + Y ^ (N-3))) ∧
    (X ^ ((2 + q) + (-1 / 2 : ℝ) + (1 + q) : ℝ) * Y ^ (((-1) + N) + ((-1) + N) + 0 : ℝ) * m ^ ((-1 / 2 : ℝ) + 0 + 0 : ℝ) ≤ (1+K) ^ (4*N) * (X ^ (4*q+5) + X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) + Y ^ (N-3))) ∧
    (X ^ ((2 + q) + (-1 / 2 : ℝ) + (-1 / 2 : ℝ) : ℝ) * Y ^ (((-1) + N) + ((-1) + N) + ((-1) + N) : ℝ) * m ^ ((-1 / 2 : ℝ) + 0 + 0 : ℝ) ≤ (1+K) ^ (4*N) * (X ^ (4*q+5) + X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) + Y ^ (N-3))) ∧
    (X ^ (0 + (1 + q) + (1 + q) : ℝ) * Y ^ (((-2) + (2 * N)) + 0 + 0 : ℝ) * m ^ (0 + 0 + 0 : ℝ) ≤ (1+K) ^ (4*N) * (X ^ (4*q+5) + X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) + Y ^ (N-3))) ∧
    (X ^ (0 + (1 + q) + (-1 / 2 : ℝ) : ℝ) * Y ^ (((-2) + (2 * N)) + 0 + ((-1) + N) : ℝ) * m ^ (0 + 0 + 0 : ℝ) ≤ (1+K) ^ (4*N) * (X ^ (4*q+5) + X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) + Y ^ (N-3))) ∧
    (X ^ (0 + (-1 / 2 : ℝ) + (1 + q) : ℝ) * Y ^ (((-2) + (2 * N)) + ((-1) + N) + 0 : ℝ) * m ^ (0 + 0 + 0 : ℝ) ≤ (1+K) ^ (4*N) * (X ^ (4*q+5) + X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) + Y ^ (N-3))) ∧
    (X ^ (0 + (-1 / 2 : ℝ) + (-1 / 2 : ℝ) : ℝ) * Y ^ (((-2) + (2 * N)) + ((-1) + N) + ((-1) + N) : ℝ) * m ^ (0 + 0 + 0 : ℝ) ≤ (1+K) ^ (4*N) * (X ^ (4*q+5) + X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) + Y ^ (N-3))) ∧
    (X ^ ((2 + q) + (1 + q) + (2 + (2 * q)) : ℝ) * Y ^ (0 + 0 + 0 : ℝ) * m ^ (0 + 0 + 0 : ℝ) ≤ (1+K) ^ (4*N) * (X ^ (4*q+5) + X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) + Y ^ (N-3))) ∧
    (X ^ ((2 + q) + (1 + q) + (-1 / 2 : ℝ) : ℝ) * Y ^ (0 + 0 + ((-2) + N) : ℝ) * m ^ (0 + 0 + 0 : ℝ) ≤ (1+K) ^ (4*N) * (X ^ (4*q+5) + X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) + Y ^ (N-3))) := by
  intro q
  exact ⟨radiusFourth_term_16 N hN hX hX1 hY hm hmX hK hcurve, radiusFourth_term_17 N hN hX hX1 hY hm hmX hK hcurve, radiusFourth_term_18 N hN hX hX1 hY hm hmX hK hcurve, radiusFourth_term_19 N hN hX hX1 hY hm hmX hK hcurve, radiusFourth_term_20 N hN hX hX1 hY hm hmX hK hcurve, radiusFourth_term_21 N hN hX hX1 hY hm hmX hK hcurve, radiusFourth_term_22 N hN hX hX1 hY hm hmX hK hcurve, radiusFourth_term_23 N hN hX hX1 hY hm hmX hK hcurve, radiusFourth_term_24 N hN hX hX1 hY hm hmX hK hcurve, radiusFourth_term_25 N hN hX hX1 hY hm hmX hK hcurve, radiusFourth_term_26 N hN hX hX1 hY hm hmX hK hcurve, radiusFourth_term_27 N hN hX hX1 hY hm hmX hK hcurve, radiusFourth_term_28 N hN hX hX1 hY hm hmX hK hcurve, radiusFourth_term_29 N hN hX hX1 hY hm hmX hK hcurve, radiusFourth_term_30 N hN hX hX1 hY hm hmX hK hcurve, radiusFourth_term_31 N hN hX hX1 hY hm hmX hK hcurve⟩

end CriticalCollapse.RiiOwnerC
