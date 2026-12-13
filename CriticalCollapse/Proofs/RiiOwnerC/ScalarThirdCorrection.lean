module

public import CriticalCollapse.Proofs.RiiOwnerC.MonomialComparison

@[expose] public section

namespace CriticalCollapse.RiiOwnerC

open Set MeasureTheory

/-- One lower-jet source monomial from arXiv v1 L.1846. -/
private theorem scalarThird_correction_term_0 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    X ^ (((-1 / 2 : ℝ) + (2 + q) + (2 + (2 * q))) : ℝ) * Y ^ ((0 + 0 + 0) : ℝ) * m ^ ((0 + 0 + 0) : ℝ) ≤ (1+K)^(6*N)*(X ^ (3*q+7/2) + Y ^ (2*N-3) * m ^ (-1 : ℝ) + X ^ (q+3/2) * Y ^ (N-2) * m ^ (-1/2 : ℝ)) := by
  intro q
  let beta := (6*N-1)/(4*N^2)
  have hz : 0 ≤ N-4 := by linarith
  have hN0 : N ≠ 0 := by linarith
  have hb : (0:ℝ) ≤ (0 + 0 + 0) := by linarith only [hN]
  have he : 0 ≤ beta*((0 + 0 + 0)-0)+(0 + 0 + 0)-0 := by
    have hid : beta*((0 + 0 + 0)-0)+(0 + 0 + 0)-0 = 0/1 := by
      dsimp [beta,q]
      field_simp
      ring
    rw [hid]
    positivity
  have ha : 0 ≤ ((-1 / 2 : ℝ) + (2 + q) + (2 + (2 * q)))+(beta*((0 + 0 + 0)-0)+(0 + 0 + 0)-0)-((7 / 2 : ℝ) + (3 * q)) := by
    have hid : ((-1 / 2 : ℝ) + (2 + q) + (2 + (2 * q)))+(beta*((0 + 0 + 0)-0)+(0 + 0 + 0)-0)-((7 / 2 : ℝ) + (3 * q)) = 0/1 := by
      dsimp [beta,q]
      field_simp
      ring
    rw [hid]
    positivity
  have HH := monomial_le_common (a := ((-1 / 2 : ℝ) + (2 + q) + (2 + (2 * q)))) (b := (0 + 0 + 0)) (d := (0 + 0 + 0))
    (A := ((7 / 2 : ℝ) + (3 * q))) (B := 0) (D := 0) (L := 6*N)
    hX hX1 hY hm hmX hK hcurve hb he (by linarith only [ha]) (by linarith only [hN])
  apply HH.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [Real.rpow_zero,mul_one]
  have ht0 : 0 ≤ X^(3*q+7/2) := by positivity
  have ht1 : 0 ≤ Y^(2*N-3)*m^(-1:ℝ) := by positivity
  have ht2 : 0 ≤ X^(q+3/2)*Y^(N-2)*m^(-1/2:ℝ) := by positivity
  ring_nf at ht0 ht1 ht2 ⊢
  linarith only [ht0,ht1,ht2]

/-- One lower-jet source monomial from arXiv v1 L.1846. -/
private theorem scalarThird_correction_term_1 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    X ^ (((-1 / 2 : ℝ) + (2 + q) + (-1 / 2 : ℝ)) : ℝ) * Y ^ ((0 + 0 + ((-2) + N)) : ℝ) * m ^ ((0 + 0 + 0) : ℝ) ≤ (1+K)^(6*N)*(X ^ (3*q+7/2) + Y ^ (2*N-3) * m ^ (-1 : ℝ) + X ^ (q+3/2) * Y ^ (N-2) * m ^ (-1/2 : ℝ)) := by
  intro q
  let beta := (6*N-1)/(4*N^2)
  have hz : 0 ≤ N-4 := by linarith
  have hN0 : N ≠ 0 := by linarith
  have hb : (((-2) + N):ℝ) ≤ (0 + 0 + ((-2) + N)) := by linarith only [hN]
  have he : 0 ≤ beta*((0 + 0 + ((-2) + N))-((-2) + N))+(0 + 0 + 0)-(-1 / 2 : ℝ) := by
    have hid : beta*((0 + 0 + ((-2) + N))-((-2) + N))+(0 + 0 + 0)-(-1 / 2 : ℝ) = 1/2 := by
      dsimp [beta,q]
      field_simp
      ring
    rw [hid]
    positivity
  have ha : 0 ≤ ((-1 / 2 : ℝ) + (2 + q) + (-1 / 2 : ℝ))+(beta*((0 + 0 + ((-2) + N))-((-2) + N))+(0 + 0 + 0)-(-1 / 2 : ℝ))-((3 / 2 : ℝ) + q) := by
    have hid : ((-1 / 2 : ℝ) + (2 + q) + (-1 / 2 : ℝ))+(beta*((0 + 0 + ((-2) + N))-((-2) + N))+(0 + 0 + 0)-(-1 / 2 : ℝ))-((3 / 2 : ℝ) + q) = 0/1 := by
      dsimp [beta,q]
      field_simp
      ring
    rw [hid]
    positivity
  have HH := monomial_le_common (a := ((-1 / 2 : ℝ) + (2 + q) + (-1 / 2 : ℝ))) (b := (0 + 0 + ((-2) + N))) (d := (0 + 0 + 0))
    (A := ((3 / 2 : ℝ) + q)) (B := ((-2) + N)) (D := (-1 / 2 : ℝ)) (L := 6*N)
    hX hX1 hY hm hmX hK hcurve hb he (by linarith only [ha]) (by linarith only [hN])
  apply HH.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  
  have ht0 : 0 ≤ X^(3*q+7/2) := by positivity
  have ht1 : 0 ≤ Y^(2*N-3)*m^(-1:ℝ) := by positivity
  have ht2 : 0 ≤ X^(q+3/2)*Y^(N-2)*m^(-1/2:ℝ) := by positivity
  ring_nf at ht0 ht1 ht2 ⊢
  linarith only [ht0,ht1,ht2]

/-- One lower-jet source monomial from arXiv v1 L.1846. -/
private theorem scalarThird_correction_term_2 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    X ^ (((-1 / 2 : ℝ) + 0 + (2 + (2 * q))) : ℝ) * Y ^ ((0 + ((-1) + (2 * N)) + 0) : ℝ) * m ^ ((0 + 0 + 0) : ℝ) ≤ (1+K)^(6*N)*(X ^ (3*q+7/2) + Y ^ (2*N-3) * m ^ (-1 : ℝ) + X ^ (q+3/2) * Y ^ (N-2) * m ^ (-1/2 : ℝ)) := by
  intro q
  let beta := (6*N-1)/(4*N^2)
  have hz : 0 ≤ N-4 := by linarith
  have hN0 : N ≠ 0 := by linarith
  have hb : (((-3) + (2 * N)):ℝ) ≤ (0 + ((-1) + (2 * N)) + 0) := by linarith only [hN]
  have he : 0 ≤ beta*((0 + ((-1) + (2 * N)) + 0)-((-3) + (2 * N)))+(0 + 0 + 0)-(-1) := by
    have hid : beta*((0 + ((-1) + (2 * N)) + 0)-((-3) + (2 * N)))+(0 + 0 + 0)-(-1) = (55 + (2 * ((N-4) ^ 2)) + (22 * (N-4)))/(2 * (N ^ 2)) := by
      dsimp [beta,q]
      field_simp
      ring
    rw [hid]
    positivity
  have ha : 0 ≤ ((-1 / 2 : ℝ) + 0 + (2 + (2 * q)))+(beta*((0 + ((-1) + (2 * N)) + 0)-((-3) + (2 * N)))+(0 + 0 + 0)-(-1))-0 := by
    have hid : ((-1 / 2 : ℝ) + 0 + (2 + (2 * q)))+(beta*((0 + ((-1) + (2 * N)) + 0)-((-3) + (2 * N)))+(0 + 0 + 0)-(-1))-0 = (159 + (9 * ((N-4) ^ 2)) + (76 * (N-4)))/(2 * (N ^ 2)) := by
      dsimp [beta,q]
      field_simp
      ring
    rw [hid]
    positivity
  have HH := monomial_le_common (a := ((-1 / 2 : ℝ) + 0 + (2 + (2 * q)))) (b := (0 + ((-1) + (2 * N)) + 0)) (d := (0 + 0 + 0))
    (A := 0) (B := ((-3) + (2 * N))) (D := (-1)) (L := 6*N)
    hX hX1 hY hm hmX hK hcurve hb he (by linarith only [ha]) (by linarith only [hN])
  apply HH.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [Real.rpow_zero,one_mul]
  have ht0 : 0 ≤ X^(3*q+7/2) := by positivity
  have ht1 : 0 ≤ Y^(2*N-3)*m^(-1:ℝ) := by positivity
  have ht2 : 0 ≤ X^(q+3/2)*Y^(N-2)*m^(-1/2:ℝ) := by positivity
  ring_nf at ht0 ht1 ht2 ⊢
  linarith only [ht0,ht1,ht2]

/-- One lower-jet source monomial from arXiv v1 L.1846. -/
private theorem scalarThird_correction_term_3 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    X ^ (((-1 / 2 : ℝ) + 0 + (-1 / 2 : ℝ)) : ℝ) * Y ^ ((0 + ((-1) + (2 * N)) + ((-2) + N)) : ℝ) * m ^ ((0 + 0 + 0) : ℝ) ≤ (1+K)^(6*N)*(X ^ (3*q+7/2) + Y ^ (2*N-3) * m ^ (-1 : ℝ) + X ^ (q+3/2) * Y ^ (N-2) * m ^ (-1/2 : ℝ)) := by
  intro q
  let beta := (6*N-1)/(4*N^2)
  have hz : 0 ≤ N-4 := by linarith
  have hN0 : N ≠ 0 := by linarith
  have hb : (((-3) + (2 * N)):ℝ) ≤ (0 + ((-1) + (2 * N)) + ((-2) + N)) := by linarith only [hN]
  have he : 0 ≤ beta*((0 + ((-1) + (2 * N)) + ((-2) + N))-((-3) + (2 * N)))+(0 + 0 + 0)-(-1) := by
    have hid : beta*((0 + ((-1) + (2 * N)) + ((-2) + N))-((-3) + (2 * N)))+(0 + 0 + 0)-(-1) = (39 + (10 * (N-4)))/(4 * N) := by
      dsimp [beta,q]
      field_simp
      ring
    rw [hid]
    positivity
  have ha : 0 ≤ ((-1 / 2 : ℝ) + 0 + (-1 / 2 : ℝ))+(beta*((0 + ((-1) + (2 * N)) + ((-2) + N))-((-3) + (2 * N)))+(0 + 0 + 0)-(-1))-0 := by
    have hid : ((-1 / 2 : ℝ) + 0 + (-1 / 2 : ℝ))+(beta*((0 + ((-1) + (2 * N)) + ((-2) + N))-((-3) + (2 * N)))+(0 + 0 + 0)-(-1))-0 = (23 + (6 * (N-4)))/(4 * N) := by
      dsimp [beta,q]
      field_simp
      ring
    rw [hid]
    positivity
  have HH := monomial_le_common (a := ((-1 / 2 : ℝ) + 0 + (-1 / 2 : ℝ))) (b := (0 + ((-1) + (2 * N)) + ((-2) + N))) (d := (0 + 0 + 0))
    (A := 0) (B := ((-3) + (2 * N))) (D := (-1)) (L := 6*N)
    hX hX1 hY hm hmX hK hcurve hb he (by linarith only [ha]) (by linarith only [hN])
  apply HH.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [Real.rpow_zero,one_mul]
  have ht0 : 0 ≤ X^(3*q+7/2) := by positivity
  have ht1 : 0 ≤ Y^(2*N-3)*m^(-1:ℝ) := by positivity
  have ht2 : 0 ≤ X^(q+3/2)*Y^(N-2)*m^(-1/2:ℝ) := by positivity
  ring_nf at ht0 ht1 ht2 ⊢
  linarith only [ht0,ht1,ht2]

/-- One lower-jet source monomial from arXiv v1 L.1846. -/
private theorem scalarThird_correction_term_4 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    X ^ (((-1 / 2 : ℝ) + (3 + (2 * q)) + (1 + q)) : ℝ) * Y ^ ((0 + 0 + 0) : ℝ) * m ^ ((0 + 0 + 0) : ℝ) ≤ (1+K)^(6*N)*(X ^ (3*q+7/2) + Y ^ (2*N-3) * m ^ (-1 : ℝ) + X ^ (q+3/2) * Y ^ (N-2) * m ^ (-1/2 : ℝ)) := by
  intro q
  let beta := (6*N-1)/(4*N^2)
  have hz : 0 ≤ N-4 := by linarith
  have hN0 : N ≠ 0 := by linarith
  have hb : (0:ℝ) ≤ (0 + 0 + 0) := by linarith only [hN]
  have he : 0 ≤ beta*((0 + 0 + 0)-0)+(0 + 0 + 0)-0 := by
    have hid : beta*((0 + 0 + 0)-0)+(0 + 0 + 0)-0 = 0/1 := by
      dsimp [beta,q]
      field_simp
      ring
    rw [hid]
    positivity
  have ha : 0 ≤ ((-1 / 2 : ℝ) + (3 + (2 * q)) + (1 + q))+(beta*((0 + 0 + 0)-0)+(0 + 0 + 0)-0)-((7 / 2 : ℝ) + (3 * q)) := by
    have hid : ((-1 / 2 : ℝ) + (3 + (2 * q)) + (1 + q))+(beta*((0 + 0 + 0)-0)+(0 + 0 + 0)-0)-((7 / 2 : ℝ) + (3 * q)) = 0/1 := by
      dsimp [beta,q]
      field_simp
      ring
    rw [hid]
    positivity
  have HH := monomial_le_common (a := ((-1 / 2 : ℝ) + (3 + (2 * q)) + (1 + q))) (b := (0 + 0 + 0)) (d := (0 + 0 + 0))
    (A := ((7 / 2 : ℝ) + (3 * q))) (B := 0) (D := 0) (L := 6*N)
    hX hX1 hY hm hmX hK hcurve hb he (by linarith only [ha]) (by linarith only [hN])
  apply HH.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [Real.rpow_zero,mul_one]
  have ht0 : 0 ≤ X^(3*q+7/2) := by positivity
  have ht1 : 0 ≤ Y^(2*N-3)*m^(-1:ℝ) := by positivity
  have ht2 : 0 ≤ X^(q+3/2)*Y^(N-2)*m^(-1/2:ℝ) := by positivity
  ring_nf at ht0 ht1 ht2 ⊢
  linarith only [ht0,ht1,ht2]

/-- One lower-jet source monomial from arXiv v1 L.1846. -/
private theorem scalarThird_correction_term_5 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    X ^ (((-1 / 2 : ℝ) + (3 + (2 * q)) + (-1 / 2 : ℝ)) : ℝ) * Y ^ ((0 + 0 + ((-1) + N)) : ℝ) * m ^ ((0 + 0 + 0) : ℝ) ≤ (1+K)^(6*N)*(X ^ (3*q+7/2) + Y ^ (2*N-3) * m ^ (-1 : ℝ) + X ^ (q+3/2) * Y ^ (N-2) * m ^ (-1/2 : ℝ)) := by
  intro q
  let beta := (6*N-1)/(4*N^2)
  have hz : 0 ≤ N-4 := by linarith
  have hN0 : N ≠ 0 := by linarith
  have hb : (((-2) + N):ℝ) ≤ (0 + 0 + ((-1) + N)) := by linarith only [hN]
  have he : 0 ≤ beta*((0 + 0 + ((-1) + N))-((-2) + N))+(0 + 0 + 0)-(-1 / 2 : ℝ) := by
    have hid : beta*((0 + 0 + ((-1) + N))-((-2) + N))+(0 + 0 + 0)-(-1 / 2 : ℝ) = (55 + (2 * ((N-4) ^ 2)) + (22 * (N-4)))/(4 * (N ^ 2)) := by
      dsimp [beta,q]
      field_simp
      ring
    rw [hid]
    positivity
  have ha : 0 ≤ ((-1 / 2 : ℝ) + (3 + (2 * q)) + (-1 / 2 : ℝ))+(beta*((0 + 0 + ((-1) + N))-((-2) + N))+(0 + 0 + 0)-(-1 / 2 : ℝ))-((3 / 2 : ℝ) + q) := by
    have hid : ((-1 / 2 : ℝ) + (3 + (2 * q)) + (-1 / 2 : ℝ))+(beta*((0 + 0 + ((-1) + N))-((-2) + N))+(0 + 0 + 0)-(-1 / 2 : ℝ))-((3 / 2 : ℝ) + q) = (143 + (8 * ((N-4) ^ 2)) + (68 * (N-4)))/(4 * (N ^ 2)) := by
      dsimp [beta,q]
      field_simp
      ring
    rw [hid]
    positivity
  have HH := monomial_le_common (a := ((-1 / 2 : ℝ) + (3 + (2 * q)) + (-1 / 2 : ℝ))) (b := (0 + 0 + ((-1) + N))) (d := (0 + 0 + 0))
    (A := ((3 / 2 : ℝ) + q)) (B := ((-2) + N)) (D := (-1 / 2 : ℝ)) (L := 6*N)
    hX hX1 hY hm hmX hK hcurve hb he (by linarith only [ha]) (by linarith only [hN])
  apply HH.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  
  have ht0 : 0 ≤ X^(3*q+7/2) := by positivity
  have ht1 : 0 ≤ Y^(2*N-3)*m^(-1:ℝ) := by positivity
  have ht2 : 0 ≤ X^(q+3/2)*Y^(N-2)*m^(-1/2:ℝ) := by positivity
  ring_nf at ht0 ht1 ht2 ⊢
  linarith only [ht0,ht1,ht2]

/-- One lower-jet source monomial from arXiv v1 L.1846. -/
private theorem scalarThird_correction_term_6 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    X ^ (((-1 / 2 : ℝ) + (2 + q) + (1 + q)) : ℝ) * Y ^ ((0 + ((-1) + N) + 0) : ℝ) * m ^ ((0 + (-1 / 2 : ℝ) + 0) : ℝ) ≤ (1+K)^(6*N)*(X ^ (3*q+7/2) + Y ^ (2*N-3) * m ^ (-1 : ℝ) + X ^ (q+3/2) * Y ^ (N-2) * m ^ (-1/2 : ℝ)) := by
  intro q
  let beta := (6*N-1)/(4*N^2)
  have hz : 0 ≤ N-4 := by linarith
  have hN0 : N ≠ 0 := by linarith
  have hb : (((-2) + N):ℝ) ≤ (0 + ((-1) + N) + 0) := by linarith only [hN]
  have he : 0 ≤ beta*((0 + ((-1) + N) + 0)-((-2) + N))+(0 + (-1 / 2 : ℝ) + 0)-(-1 / 2 : ℝ) := by
    have hid : beta*((0 + ((-1) + N) + 0)-((-2) + N))+(0 + (-1 / 2 : ℝ) + 0)-(-1 / 2 : ℝ) = (23 + (6 * (N-4)))/(4 * (N ^ 2)) := by
      dsimp [beta,q]
      field_simp
      ring
    rw [hid]
    positivity
  have ha : 0 ≤ ((-1 / 2 : ℝ) + (2 + q) + (1 + q))+(beta*((0 + ((-1) + N) + 0)-((-2) + N))+(0 + (-1 / 2 : ℝ) + 0)-(-1 / 2 : ℝ))-((3 / 2 : ℝ) + q) := by
    have hid : ((-1 / 2 : ℝ) + (2 + q) + (1 + q))+(beta*((0 + ((-1) + N) + 0)-((-2) + N))+(0 + (-1 / 2 : ℝ) + 0)-(-1 / 2 : ℝ))-((3 / 2 : ℝ) + q) = (143 + (8 * ((N-4) ^ 2)) + (68 * (N-4)))/(4 * (N ^ 2)) := by
      dsimp [beta,q]
      field_simp
      ring
    rw [hid]
    positivity
  have HH := monomial_le_common (a := ((-1 / 2 : ℝ) + (2 + q) + (1 + q))) (b := (0 + ((-1) + N) + 0)) (d := (0 + (-1 / 2 : ℝ) + 0))
    (A := ((3 / 2 : ℝ) + q)) (B := ((-2) + N)) (D := (-1 / 2 : ℝ)) (L := 6*N)
    hX hX1 hY hm hmX hK hcurve hb he (by linarith only [ha]) (by linarith only [hN])
  apply HH.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  
  have ht0 : 0 ≤ X^(3*q+7/2) := by positivity
  have ht1 : 0 ≤ Y^(2*N-3)*m^(-1:ℝ) := by positivity
  have ht2 : 0 ≤ X^(q+3/2)*Y^(N-2)*m^(-1/2:ℝ) := by positivity
  ring_nf at ht0 ht1 ht2 ⊢
  linarith only [ht0,ht1,ht2]

/-- One lower-jet source monomial from arXiv v1 L.1846. -/
private theorem scalarThird_correction_term_7 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    X ^ (((-1 / 2 : ℝ) + (2 + q) + (-1 / 2 : ℝ)) : ℝ) * Y ^ ((0 + ((-1) + N) + ((-1) + N)) : ℝ) * m ^ ((0 + (-1 / 2 : ℝ) + 0) : ℝ) ≤ (1+K)^(6*N)*(X ^ (3*q+7/2) + Y ^ (2*N-3) * m ^ (-1 : ℝ) + X ^ (q+3/2) * Y ^ (N-2) * m ^ (-1/2 : ℝ)) := by
  intro q
  let beta := (6*N-1)/(4*N^2)
  have hz : 0 ≤ N-4 := by linarith
  have hN0 : N ≠ 0 := by linarith
  have hb : (((-3) + (2 * N)):ℝ) ≤ (0 + ((-1) + N) + ((-1) + N)) := by linarith only [hN]
  have he : 0 ≤ beta*((0 + ((-1) + N) + ((-1) + N))-((-3) + (2 * N)))+(0 + (-1 / 2 : ℝ) + 0)-(-1) := by
    have hid : beta*((0 + ((-1) + N) + ((-1) + N))-((-3) + (2 * N)))+(0 + (-1 / 2 : ℝ) + 0)-(-1) = (55 + (2 * ((N-4) ^ 2)) + (22 * (N-4)))/(4 * (N ^ 2)) := by
      dsimp [beta,q]
      field_simp
      ring
    rw [hid]
    positivity
  have ha : 0 ≤ ((-1 / 2 : ℝ) + (2 + q) + (-1 / 2 : ℝ))+(beta*((0 + ((-1) + N) + ((-1) + N))-((-3) + (2 * N)))+(0 + (-1 / 2 : ℝ) + 0)-(-1))-0 := by
    have hid : ((-1 / 2 : ℝ) + (2 + q) + (-1 / 2 : ℝ))+(beta*((0 + ((-1) + N) + ((-1) + N))-((-3) + (2 * N)))+(0 + (-1 / 2 : ℝ) + 0)-(-1))-0 = (175 + (10 * ((N-4) ^ 2)) + (84 * (N-4)))/(4 * (N ^ 2)) := by
      dsimp [beta,q]
      field_simp
      ring
    rw [hid]
    positivity
  have HH := monomial_le_common (a := ((-1 / 2 : ℝ) + (2 + q) + (-1 / 2 : ℝ))) (b := (0 + ((-1) + N) + ((-1) + N))) (d := (0 + (-1 / 2 : ℝ) + 0))
    (A := 0) (B := ((-3) + (2 * N))) (D := (-1)) (L := 6*N)
    hX hX1 hY hm hmX hK hcurve hb he (by linarith only [ha]) (by linarith only [hN])
  apply HH.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [Real.rpow_zero,one_mul]
  have ht0 : 0 ≤ X^(3*q+7/2) := by positivity
  have ht1 : 0 ≤ Y^(2*N-3)*m^(-1:ℝ) := by positivity
  have ht2 : 0 ≤ X^(q+3/2)*Y^(N-2)*m^(-1/2:ℝ) := by positivity
  ring_nf at ht0 ht1 ht2 ⊢
  linarith only [ht0,ht1,ht2]

/-- One lower-jet source monomial from arXiv v1 L.1846. -/
private theorem scalarThird_correction_term_8 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    X ^ (((-1 / 2 : ℝ) + 0 + (1 + q)) : ℝ) * Y ^ ((0 + ((-2) + (2 * N)) + 0) : ℝ) * m ^ ((0 + 0 + 0) : ℝ) ≤ (1+K)^(6*N)*(X ^ (3*q+7/2) + Y ^ (2*N-3) * m ^ (-1 : ℝ) + X ^ (q+3/2) * Y ^ (N-2) * m ^ (-1/2 : ℝ)) := by
  intro q
  let beta := (6*N-1)/(4*N^2)
  have hz : 0 ≤ N-4 := by linarith
  have hN0 : N ≠ 0 := by linarith
  have hb : (((-3) + (2 * N)):ℝ) ≤ (0 + ((-2) + (2 * N)) + 0) := by linarith only [hN]
  have he : 0 ≤ beta*((0 + ((-2) + (2 * N)) + 0)-((-3) + (2 * N)))+(0 + 0 + 0)-(-1) := by
    have hid : beta*((0 + ((-2) + (2 * N)) + 0)-((-3) + (2 * N)))+(0 + 0 + 0)-(-1) = (87 + (4 * ((N-4) ^ 2)) + (38 * (N-4)))/(4 * (N ^ 2)) := by
      dsimp [beta,q]
      field_simp
      ring
    rw [hid]
    positivity
  have ha : 0 ≤ ((-1 / 2 : ℝ) + 0 + (1 + q))+(beta*((0 + ((-2) + (2 * N)) + 0)-((-3) + (2 * N)))+(0 + 0 + 0)-(-1))-0 := by
    have hid : ((-1 / 2 : ℝ) + 0 + (1 + q))+(beta*((0 + ((-2) + (2 * N)) + 0)-((-3) + (2 * N)))+(0 + 0 + 0)-(-1))-0 = (175 + (10 * ((N-4) ^ 2)) + (84 * (N-4)))/(4 * (N ^ 2)) := by
      dsimp [beta,q]
      field_simp
      ring
    rw [hid]
    positivity
  have HH := monomial_le_common (a := ((-1 / 2 : ℝ) + 0 + (1 + q))) (b := (0 + ((-2) + (2 * N)) + 0)) (d := (0 + 0 + 0))
    (A := 0) (B := ((-3) + (2 * N))) (D := (-1)) (L := 6*N)
    hX hX1 hY hm hmX hK hcurve hb he (by linarith only [ha]) (by linarith only [hN])
  apply HH.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [Real.rpow_zero,one_mul]
  have ht0 : 0 ≤ X^(3*q+7/2) := by positivity
  have ht1 : 0 ≤ Y^(2*N-3)*m^(-1:ℝ) := by positivity
  have ht2 : 0 ≤ X^(q+3/2)*Y^(N-2)*m^(-1/2:ℝ) := by positivity
  ring_nf at ht0 ht1 ht2 ⊢
  linarith only [ht0,ht1,ht2]

/-- One lower-jet source monomial from arXiv v1 L.1846. -/
private theorem scalarThird_correction_term_9 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    X ^ (((-1 / 2 : ℝ) + 0 + (-1 / 2 : ℝ)) : ℝ) * Y ^ ((0 + ((-2) + (2 * N)) + ((-1) + N)) : ℝ) * m ^ ((0 + 0 + 0) : ℝ) ≤ (1+K)^(6*N)*(X ^ (3*q+7/2) + Y ^ (2*N-3) * m ^ (-1 : ℝ) + X ^ (q+3/2) * Y ^ (N-2) * m ^ (-1/2 : ℝ)) := by
  intro q
  let beta := (6*N-1)/(4*N^2)
  have hz : 0 ≤ N-4 := by linarith
  have hN0 : N ≠ 0 := by linarith
  have hb : (((-3) + (2 * N)):ℝ) ≤ (0 + ((-2) + (2 * N)) + ((-1) + N)) := by linarith only [hN]
  have he : 0 ≤ beta*((0 + ((-2) + (2 * N)) + ((-1) + N))-((-3) + (2 * N)))+(0 + 0 + 0)-(-1) := by
    have hid : beta*((0 + ((-2) + (2 * N)) + ((-1) + N))-((-3) + (2 * N)))+(0 + 0 + 0)-(-1) = (39 + (10 * (N-4)))/(4 * N) := by
      dsimp [beta,q]
      field_simp
      ring
    rw [hid]
    positivity
  have ha : 0 ≤ ((-1 / 2 : ℝ) + 0 + (-1 / 2 : ℝ))+(beta*((0 + ((-2) + (2 * N)) + ((-1) + N))-((-3) + (2 * N)))+(0 + 0 + 0)-(-1))-0 := by
    have hid : ((-1 / 2 : ℝ) + 0 + (-1 / 2 : ℝ))+(beta*((0 + ((-2) + (2 * N)) + ((-1) + N))-((-3) + (2 * N)))+(0 + 0 + 0)-(-1))-0 = (23 + (6 * (N-4)))/(4 * N) := by
      dsimp [beta,q]
      field_simp
      ring
    rw [hid]
    positivity
  have HH := monomial_le_common (a := ((-1 / 2 : ℝ) + 0 + (-1 / 2 : ℝ))) (b := (0 + ((-2) + (2 * N)) + ((-1) + N))) (d := (0 + 0 + 0))
    (A := 0) (B := ((-3) + (2 * N))) (D := (-1)) (L := 6*N)
    hX hX1 hY hm hmX hK hcurve hb he (by linarith only [ha]) (by linarith only [hN])
  apply HH.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [Real.rpow_zero,one_mul]
  have ht0 : 0 ≤ X^(3*q+7/2) := by positivity
  have ht1 : 0 ≤ Y^(2*N-3)*m^(-1:ℝ) := by positivity
  have ht2 : 0 ≤ X^(q+3/2)*Y^(N-2)*m^(-1/2:ℝ) := by positivity
  ring_nf at ht0 ht1 ht2 ⊢
  linarith only [ht0,ht1,ht2]

/-- One lower-jet source monomial from arXiv v1 L.1846. -/
private theorem scalarThird_correction_term_10 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    X ^ (((-3 / 2 : ℝ) + (2 + q) + (2 + q) + (1 + q)) : ℝ) * Y ^ ((0 + 0 + 0 + 0) : ℝ) * m ^ ((0 + 0 + 0 + 0) : ℝ) ≤ (1+K)^(6*N)*(X ^ (3*q+7/2) + Y ^ (2*N-3) * m ^ (-1 : ℝ) + X ^ (q+3/2) * Y ^ (N-2) * m ^ (-1/2 : ℝ)) := by
  intro q
  let beta := (6*N-1)/(4*N^2)
  have hz : 0 ≤ N-4 := by linarith
  have hN0 : N ≠ 0 := by linarith
  have hb : (0:ℝ) ≤ (0 + 0 + 0 + 0) := by linarith only [hN]
  have he : 0 ≤ beta*((0 + 0 + 0 + 0)-0)+(0 + 0 + 0 + 0)-0 := by
    have hid : beta*((0 + 0 + 0 + 0)-0)+(0 + 0 + 0 + 0)-0 = 0/1 := by
      dsimp [beta,q]
      field_simp
      ring
    rw [hid]
    positivity
  have ha : 0 ≤ ((-3 / 2 : ℝ) + (2 + q) + (2 + q) + (1 + q))+(beta*((0 + 0 + 0 + 0)-0)+(0 + 0 + 0 + 0)-0)-((7 / 2 : ℝ) + (3 * q)) := by
    have hid : ((-3 / 2 : ℝ) + (2 + q) + (2 + q) + (1 + q))+(beta*((0 + 0 + 0 + 0)-0)+(0 + 0 + 0 + 0)-0)-((7 / 2 : ℝ) + (3 * q)) = 0/1 := by
      dsimp [beta,q]
      field_simp
      ring
    rw [hid]
    positivity
  have HH := monomial_le_common (a := ((-3 / 2 : ℝ) + (2 + q) + (2 + q) + (1 + q))) (b := (0 + 0 + 0 + 0)) (d := (0 + 0 + 0 + 0))
    (A := ((7 / 2 : ℝ) + (3 * q))) (B := 0) (D := 0) (L := 6*N)
    hX hX1 hY hm hmX hK hcurve hb he (by linarith only [ha]) (by linarith only [hN])
  apply HH.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [Real.rpow_zero,mul_one]
  have ht0 : 0 ≤ X^(3*q+7/2) := by positivity
  have ht1 : 0 ≤ Y^(2*N-3)*m^(-1:ℝ) := by positivity
  have ht2 : 0 ≤ X^(q+3/2)*Y^(N-2)*m^(-1/2:ℝ) := by positivity
  ring_nf at ht0 ht1 ht2 ⊢
  linarith only [ht0,ht1,ht2]

/-- One lower-jet source monomial from arXiv v1 L.1846. -/
private theorem scalarThird_correction_term_11 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    X ^ (((-3 / 2 : ℝ) + (2 + q) + (2 + q) + (-1 / 2 : ℝ)) : ℝ) * Y ^ ((0 + 0 + 0 + ((-1) + N)) : ℝ) * m ^ ((0 + 0 + 0 + 0) : ℝ) ≤ (1+K)^(6*N)*(X ^ (3*q+7/2) + Y ^ (2*N-3) * m ^ (-1 : ℝ) + X ^ (q+3/2) * Y ^ (N-2) * m ^ (-1/2 : ℝ)) := by
  intro q
  let beta := (6*N-1)/(4*N^2)
  have hz : 0 ≤ N-4 := by linarith
  have hN0 : N ≠ 0 := by linarith
  have hb : (((-2) + N):ℝ) ≤ (0 + 0 + 0 + ((-1) + N)) := by linarith only [hN]
  have he : 0 ≤ beta*((0 + 0 + 0 + ((-1) + N))-((-2) + N))+(0 + 0 + 0 + 0)-(-1 / 2 : ℝ) := by
    have hid : beta*((0 + 0 + 0 + ((-1) + N))-((-2) + N))+(0 + 0 + 0 + 0)-(-1 / 2 : ℝ) = (55 + (2 * ((N-4) ^ 2)) + (22 * (N-4)))/(4 * (N ^ 2)) := by
      dsimp [beta,q]
      field_simp
      ring
    rw [hid]
    positivity
  have ha : 0 ≤ ((-3 / 2 : ℝ) + (2 + q) + (2 + q) + (-1 / 2 : ℝ))+(beta*((0 + 0 + 0 + ((-1) + N))-((-2) + N))+(0 + 0 + 0 + 0)-(-1 / 2 : ℝ))-((3 / 2 : ℝ) + q) := by
    have hid : ((-3 / 2 : ℝ) + (2 + q) + (2 + q) + (-1 / 2 : ℝ))+(beta*((0 + 0 + 0 + ((-1) + N))-((-2) + N))+(0 + 0 + 0 + 0)-(-1 / 2 : ℝ))-((3 / 2 : ℝ) + q) = (143 + (8 * ((N-4) ^ 2)) + (68 * (N-4)))/(4 * (N ^ 2)) := by
      dsimp [beta,q]
      field_simp
      ring
    rw [hid]
    positivity
  have HH := monomial_le_common (a := ((-3 / 2 : ℝ) + (2 + q) + (2 + q) + (-1 / 2 : ℝ))) (b := (0 + 0 + 0 + ((-1) + N))) (d := (0 + 0 + 0 + 0))
    (A := ((3 / 2 : ℝ) + q)) (B := ((-2) + N)) (D := (-1 / 2 : ℝ)) (L := 6*N)
    hX hX1 hY hm hmX hK hcurve hb he (by linarith only [ha]) (by linarith only [hN])
  apply HH.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  
  have ht0 : 0 ≤ X^(3*q+7/2) := by positivity
  have ht1 : 0 ≤ Y^(2*N-3)*m^(-1:ℝ) := by positivity
  have ht2 : 0 ≤ X^(q+3/2)*Y^(N-2)*m^(-1/2:ℝ) := by positivity
  ring_nf at ht0 ht1 ht2 ⊢
  linarith only [ht0,ht1,ht2]

/-- One lower-jet source monomial from arXiv v1 L.1846. -/
private theorem scalarThird_correction_term_12 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    X ^ (((-3 / 2 : ℝ) + (2 + q) + 0 + (1 + q)) : ℝ) * Y ^ ((0 + 0 + ((-1) + (2 * N)) + 0) : ℝ) * m ^ ((0 + 0 + 0 + 0) : ℝ) ≤ (1+K)^(6*N)*(X ^ (3*q+7/2) + Y ^ (2*N-3) * m ^ (-1 : ℝ) + X ^ (q+3/2) * Y ^ (N-2) * m ^ (-1/2 : ℝ)) := by
  intro q
  let beta := (6*N-1)/(4*N^2)
  have hz : 0 ≤ N-4 := by linarith
  have hN0 : N ≠ 0 := by linarith
  have hb : (((-3) + (2 * N)):ℝ) ≤ (0 + 0 + ((-1) + (2 * N)) + 0) := by linarith only [hN]
  have he : 0 ≤ beta*((0 + 0 + ((-1) + (2 * N)) + 0)-((-3) + (2 * N)))+(0 + 0 + 0 + 0)-(-1) := by
    have hid : beta*((0 + 0 + ((-1) + (2 * N)) + 0)-((-3) + (2 * N)))+(0 + 0 + 0 + 0)-(-1) = (55 + (2 * ((N-4) ^ 2)) + (22 * (N-4)))/(2 * (N ^ 2)) := by
      dsimp [beta,q]
      field_simp
      ring
    rw [hid]
    positivity
  have ha : 0 ≤ ((-3 / 2 : ℝ) + (2 + q) + 0 + (1 + q))+(beta*((0 + 0 + ((-1) + (2 * N)) + 0)-((-3) + (2 * N)))+(0 + 0 + 0 + 0)-(-1))-0 := by
    have hid : ((-3 / 2 : ℝ) + (2 + q) + 0 + (1 + q))+(beta*((0 + 0 + ((-1) + (2 * N)) + 0)-((-3) + (2 * N)))+(0 + 0 + 0 + 0)-(-1))-0 = (159 + (9 * ((N-4) ^ 2)) + (76 * (N-4)))/(2 * (N ^ 2)) := by
      dsimp [beta,q]
      field_simp
      ring
    rw [hid]
    positivity
  have HH := monomial_le_common (a := ((-3 / 2 : ℝ) + (2 + q) + 0 + (1 + q))) (b := (0 + 0 + ((-1) + (2 * N)) + 0)) (d := (0 + 0 + 0 + 0))
    (A := 0) (B := ((-3) + (2 * N))) (D := (-1)) (L := 6*N)
    hX hX1 hY hm hmX hK hcurve hb he (by linarith only [ha]) (by linarith only [hN])
  apply HH.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [Real.rpow_zero,one_mul]
  have ht0 : 0 ≤ X^(3*q+7/2) := by positivity
  have ht1 : 0 ≤ Y^(2*N-3)*m^(-1:ℝ) := by positivity
  have ht2 : 0 ≤ X^(q+3/2)*Y^(N-2)*m^(-1/2:ℝ) := by positivity
  ring_nf at ht0 ht1 ht2 ⊢
  linarith only [ht0,ht1,ht2]

/-- One lower-jet source monomial from arXiv v1 L.1846. -/
private theorem scalarThird_correction_term_13 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    X ^ (((-3 / 2 : ℝ) + (2 + q) + 0 + (-1 / 2 : ℝ)) : ℝ) * Y ^ ((0 + 0 + ((-1) + (2 * N)) + ((-1) + N)) : ℝ) * m ^ ((0 + 0 + 0 + 0) : ℝ) ≤ (1+K)^(6*N)*(X ^ (3*q+7/2) + Y ^ (2*N-3) * m ^ (-1 : ℝ) + X ^ (q+3/2) * Y ^ (N-2) * m ^ (-1/2 : ℝ)) := by
  intro q
  let beta := (6*N-1)/(4*N^2)
  have hz : 0 ≤ N-4 := by linarith
  have hN0 : N ≠ 0 := by linarith
  have hb : (((-3) + (2 * N)):ℝ) ≤ (0 + 0 + ((-1) + (2 * N)) + ((-1) + N)) := by linarith only [hN]
  have he : 0 ≤ beta*((0 + 0 + ((-1) + (2 * N)) + ((-1) + N))-((-3) + (2 * N)))+(0 + 0 + 0 + 0)-(-1) := by
    have hid : beta*((0 + 0 + ((-1) + (2 * N)) + ((-1) + N))-((-3) + (2 * N)))+(0 + 0 + 0 + 0)-(-1) = (179 + (10 * ((N-4) ^ 2)) + (85 * (N-4)))/(4 * (N ^ 2)) := by
      dsimp [beta,q]
      field_simp
      ring
    rw [hid]
    positivity
  have ha : 0 ≤ ((-3 / 2 : ℝ) + (2 + q) + 0 + (-1 / 2 : ℝ))+(beta*((0 + 0 + ((-1) + (2 * N)) + ((-1) + N))-((-3) + (2 * N)))+(0 + 0 + 0 + 0)-(-1))-0 := by
    have hid : ((-3 / 2 : ℝ) + (2 + q) + 0 + (-1 / 2 : ℝ))+(beta*((0 + 0 + ((-1) + (2 * N)) + ((-1) + N))-((-3) + (2 * N)))+(0 + 0 + 0 + 0)-(-1))-0 = (235 + (14 * ((N-4) ^ 2)) + (115 * (N-4)))/(4 * (N ^ 2)) := by
      dsimp [beta,q]
      field_simp
      ring
    rw [hid]
    positivity
  have HH := monomial_le_common (a := ((-3 / 2 : ℝ) + (2 + q) + 0 + (-1 / 2 : ℝ))) (b := (0 + 0 + ((-1) + (2 * N)) + ((-1) + N))) (d := (0 + 0 + 0 + 0))
    (A := 0) (B := ((-3) + (2 * N))) (D := (-1)) (L := 6*N)
    hX hX1 hY hm hmX hK hcurve hb he (by linarith only [ha]) (by linarith only [hN])
  apply HH.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [Real.rpow_zero,one_mul]
  have ht0 : 0 ≤ X^(3*q+7/2) := by positivity
  have ht1 : 0 ≤ Y^(2*N-3)*m^(-1:ℝ) := by positivity
  have ht2 : 0 ≤ X^(q+3/2)*Y^(N-2)*m^(-1/2:ℝ) := by positivity
  ring_nf at ht0 ht1 ht2 ⊢
  linarith only [ht0,ht1,ht2]

/-- One lower-jet source monomial from arXiv v1 L.1846. -/
private theorem scalarThird_correction_term_14 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    X ^ (((-3 / 2 : ℝ) + 0 + (2 + q) + (1 + q)) : ℝ) * Y ^ ((0 + ((-1) + (2 * N)) + 0 + 0) : ℝ) * m ^ ((0 + 0 + 0 + 0) : ℝ) ≤ (1+K)^(6*N)*(X ^ (3*q+7/2) + Y ^ (2*N-3) * m ^ (-1 : ℝ) + X ^ (q+3/2) * Y ^ (N-2) * m ^ (-1/2 : ℝ)) := by
  intro q
  let beta := (6*N-1)/(4*N^2)
  have hz : 0 ≤ N-4 := by linarith
  have hN0 : N ≠ 0 := by linarith
  have hb : (((-3) + (2 * N)):ℝ) ≤ (0 + ((-1) + (2 * N)) + 0 + 0) := by linarith only [hN]
  have he : 0 ≤ beta*((0 + ((-1) + (2 * N)) + 0 + 0)-((-3) + (2 * N)))+(0 + 0 + 0 + 0)-(-1) := by
    have hid : beta*((0 + ((-1) + (2 * N)) + 0 + 0)-((-3) + (2 * N)))+(0 + 0 + 0 + 0)-(-1) = (55 + (2 * ((N-4) ^ 2)) + (22 * (N-4)))/(2 * (N ^ 2)) := by
      dsimp [beta,q]
      field_simp
      ring
    rw [hid]
    positivity
  have ha : 0 ≤ ((-3 / 2 : ℝ) + 0 + (2 + q) + (1 + q))+(beta*((0 + ((-1) + (2 * N)) + 0 + 0)-((-3) + (2 * N)))+(0 + 0 + 0 + 0)-(-1))-0 := by
    have hid : ((-3 / 2 : ℝ) + 0 + (2 + q) + (1 + q))+(beta*((0 + ((-1) + (2 * N)) + 0 + 0)-((-3) + (2 * N)))+(0 + 0 + 0 + 0)-(-1))-0 = (159 + (9 * ((N-4) ^ 2)) + (76 * (N-4)))/(2 * (N ^ 2)) := by
      dsimp [beta,q]
      field_simp
      ring
    rw [hid]
    positivity
  have HH := monomial_le_common (a := ((-3 / 2 : ℝ) + 0 + (2 + q) + (1 + q))) (b := (0 + ((-1) + (2 * N)) + 0 + 0)) (d := (0 + 0 + 0 + 0))
    (A := 0) (B := ((-3) + (2 * N))) (D := (-1)) (L := 6*N)
    hX hX1 hY hm hmX hK hcurve hb he (by linarith only [ha]) (by linarith only [hN])
  apply HH.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [Real.rpow_zero,one_mul]
  have ht0 : 0 ≤ X^(3*q+7/2) := by positivity
  have ht1 : 0 ≤ Y^(2*N-3)*m^(-1:ℝ) := by positivity
  have ht2 : 0 ≤ X^(q+3/2)*Y^(N-2)*m^(-1/2:ℝ) := by positivity
  ring_nf at ht0 ht1 ht2 ⊢
  linarith only [ht0,ht1,ht2]

/-- One lower-jet source monomial from arXiv v1 L.1846. -/
private theorem scalarThird_correction_term_15 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    X ^ (((-3 / 2 : ℝ) + 0 + (2 + q) + (-1 / 2 : ℝ)) : ℝ) * Y ^ ((0 + ((-1) + (2 * N)) + 0 + ((-1) + N)) : ℝ) * m ^ ((0 + 0 + 0 + 0) : ℝ) ≤ (1+K)^(6*N)*(X ^ (3*q+7/2) + Y ^ (2*N-3) * m ^ (-1 : ℝ) + X ^ (q+3/2) * Y ^ (N-2) * m ^ (-1/2 : ℝ)) := by
  intro q
  let beta := (6*N-1)/(4*N^2)
  have hz : 0 ≤ N-4 := by linarith
  have hN0 : N ≠ 0 := by linarith
  have hb : (((-3) + (2 * N)):ℝ) ≤ (0 + ((-1) + (2 * N)) + 0 + ((-1) + N)) := by linarith only [hN]
  have he : 0 ≤ beta*((0 + ((-1) + (2 * N)) + 0 + ((-1) + N))-((-3) + (2 * N)))+(0 + 0 + 0 + 0)-(-1) := by
    have hid : beta*((0 + ((-1) + (2 * N)) + 0 + ((-1) + N))-((-3) + (2 * N)))+(0 + 0 + 0 + 0)-(-1) = (179 + (10 * ((N-4) ^ 2)) + (85 * (N-4)))/(4 * (N ^ 2)) := by
      dsimp [beta,q]
      field_simp
      ring
    rw [hid]
    positivity
  have ha : 0 ≤ ((-3 / 2 : ℝ) + 0 + (2 + q) + (-1 / 2 : ℝ))+(beta*((0 + ((-1) + (2 * N)) + 0 + ((-1) + N))-((-3) + (2 * N)))+(0 + 0 + 0 + 0)-(-1))-0 := by
    have hid : ((-3 / 2 : ℝ) + 0 + (2 + q) + (-1 / 2 : ℝ))+(beta*((0 + ((-1) + (2 * N)) + 0 + ((-1) + N))-((-3) + (2 * N)))+(0 + 0 + 0 + 0)-(-1))-0 = (235 + (14 * ((N-4) ^ 2)) + (115 * (N-4)))/(4 * (N ^ 2)) := by
      dsimp [beta,q]
      field_simp
      ring
    rw [hid]
    positivity
  have HH := monomial_le_common (a := ((-3 / 2 : ℝ) + 0 + (2 + q) + (-1 / 2 : ℝ))) (b := (0 + ((-1) + (2 * N)) + 0 + ((-1) + N))) (d := (0 + 0 + 0 + 0))
    (A := 0) (B := ((-3) + (2 * N))) (D := (-1)) (L := 6*N)
    hX hX1 hY hm hmX hK hcurve hb he (by linarith only [ha]) (by linarith only [hN])
  apply HH.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [Real.rpow_zero,one_mul]
  have ht0 : 0 ≤ X^(3*q+7/2) := by positivity
  have ht1 : 0 ≤ Y^(2*N-3)*m^(-1:ℝ) := by positivity
  have ht2 : 0 ≤ X^(q+3/2)*Y^(N-2)*m^(-1/2:ℝ) := by positivity
  ring_nf at ht0 ht1 ht2 ⊢
  linarith only [ht0,ht1,ht2]

/-- One lower-jet source monomial from arXiv v1 L.1846. -/
private theorem scalarThird_correction_term_16 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    X ^ (((-3 / 2 : ℝ) + 0 + 0 + (1 + q)) : ℝ) * Y ^ ((0 + ((-1) + (2 * N)) + ((-1) + (2 * N)) + 0) : ℝ) * m ^ ((0 + 0 + 0 + 0) : ℝ) ≤ (1+K)^(6*N)*(X ^ (3*q+7/2) + Y ^ (2*N-3) * m ^ (-1 : ℝ) + X ^ (q+3/2) * Y ^ (N-2) * m ^ (-1/2 : ℝ)) := by
  intro q
  let beta := (6*N-1)/(4*N^2)
  have hz : 0 ≤ N-4 := by linarith
  have hN0 : N ≠ 0 := by linarith
  have hb : (((-3) + (2 * N)):ℝ) ≤ (0 + ((-1) + (2 * N)) + ((-1) + (2 * N)) + 0) := by linarith only [hN]
  have he : 0 ≤ beta*((0 + ((-1) + (2 * N)) + ((-1) + (2 * N)) + 0)-((-3) + (2 * N)))+(0 + 0 + 0 + 0)-(-1) := by
    have hid : beta*((0 + ((-1) + (2 * N)) + ((-1) + (2 * N)) + 0)-((-3) + (2 * N)))+(0 + 0 + 0 + 0)-(-1) = (271 + (16 * ((N-4) ^ 2)) + (132 * (N-4)))/(4 * (N ^ 2)) := by
      dsimp [beta,q]
      field_simp
      ring
    rw [hid]
    positivity
  have ha : 0 ≤ ((-3 / 2 : ℝ) + 0 + 0 + (1 + q))+(beta*((0 + ((-1) + (2 * N)) + ((-1) + (2 * N)) + 0)-((-3) + (2 * N)))+(0 + 0 + 0 + 0)-(-1))-0 := by
    have hid : ((-3 / 2 : ℝ) + 0 + 0 + (1 + q))+(beta*((0 + ((-1) + (2 * N)) + ((-1) + (2 * N)) + 0)-((-3) + (2 * N)))+(0 + 0 + 0 + 0)-(-1))-0 = (295 + (18 * ((N-4) ^ 2)) + (146 * (N-4)))/(4 * (N ^ 2)) := by
      dsimp [beta,q]
      field_simp
      ring
    rw [hid]
    positivity
  have HH := monomial_le_common (a := ((-3 / 2 : ℝ) + 0 + 0 + (1 + q))) (b := (0 + ((-1) + (2 * N)) + ((-1) + (2 * N)) + 0)) (d := (0 + 0 + 0 + 0))
    (A := 0) (B := ((-3) + (2 * N))) (D := (-1)) (L := 6*N)
    hX hX1 hY hm hmX hK hcurve hb he (by linarith only [ha]) (by linarith only [hN])
  apply HH.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [Real.rpow_zero,one_mul]
  have ht0 : 0 ≤ X^(3*q+7/2) := by positivity
  have ht1 : 0 ≤ Y^(2*N-3)*m^(-1:ℝ) := by positivity
  have ht2 : 0 ≤ X^(q+3/2)*Y^(N-2)*m^(-1/2:ℝ) := by positivity
  ring_nf at ht0 ht1 ht2 ⊢
  linarith only [ht0,ht1,ht2]

/-- One lower-jet source monomial from arXiv v1 L.1846. -/
private theorem scalarThird_correction_term_17 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    X ^ (((-3 / 2 : ℝ) + 0 + 0 + (-1 / 2 : ℝ)) : ℝ) * Y ^ ((0 + ((-1) + (2 * N)) + ((-1) + (2 * N)) + ((-1) + N)) : ℝ) * m ^ ((0 + 0 + 0 + 0) : ℝ) ≤ (1+K)^(6*N)*(X ^ (3*q+7/2) + Y ^ (2*N-3) * m ^ (-1 : ℝ) + X ^ (q+3/2) * Y ^ (N-2) * m ^ (-1/2 : ℝ)) := by
  intro q
  let beta := (6*N-1)/(4*N^2)
  have hz : 0 ≤ N-4 := by linarith
  have hN0 : N ≠ 0 := by linarith
  have hb : (((-3) + (2 * N)):ℝ) ≤ (0 + ((-1) + (2 * N)) + ((-1) + (2 * N)) + ((-1) + N)) := by linarith only [hN]
  have he : 0 ≤ beta*((0 + ((-1) + (2 * N)) + ((-1) + (2 * N)) + ((-1) + N))-((-3) + (2 * N)))+(0 + 0 + 0 + 0)-(-1) := by
    have hid : beta*((0 + ((-1) + (2 * N)) + ((-1) + (2 * N)) + ((-1) + N))-((-3) + (2 * N)))+(0 + 0 + 0 + 0)-(-1) = (85 + (22 * (N-4)))/(4 * N) := by
      dsimp [beta,q]
      field_simp
      ring
    rw [hid]
    positivity
  have ha : 0 ≤ ((-3 / 2 : ℝ) + 0 + 0 + (-1 / 2 : ℝ))+(beta*((0 + ((-1) + (2 * N)) + ((-1) + (2 * N)) + ((-1) + N))-((-3) + (2 * N)))+(0 + 0 + 0 + 0)-(-1))-0 := by
    have hid : ((-3 / 2 : ℝ) + 0 + 0 + (-1 / 2 : ℝ))+(beta*((0 + ((-1) + (2 * N)) + ((-1) + (2 * N)) + ((-1) + N))-((-3) + (2 * N)))+(0 + 0 + 0 + 0)-(-1))-0 = (53 + (14 * (N-4)))/(4 * N) := by
      dsimp [beta,q]
      field_simp
      ring
    rw [hid]
    positivity
  have HH := monomial_le_common (a := ((-3 / 2 : ℝ) + 0 + 0 + (-1 / 2 : ℝ))) (b := (0 + ((-1) + (2 * N)) + ((-1) + (2 * N)) + ((-1) + N))) (d := (0 + 0 + 0 + 0))
    (A := 0) (B := ((-3) + (2 * N))) (D := (-1)) (L := 6*N)
    hX hX1 hY hm hmX hK hcurve hb he (by linarith only [ha]) (by linarith only [hN])
  apply HH.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [Real.rpow_zero,one_mul]
  have ht0 : 0 ≤ X^(3*q+7/2) := by positivity
  have ht1 : 0 ≤ Y^(2*N-3)*m^(-1:ℝ) := by positivity
  have ht2 : 0 ≤ X^(q+3/2)*Y^(N-2)*m^(-1/2:ℝ) := by positivity
  ring_nf at ht0 ht1 ht2 ⊢
  linarith only [ht0,ht1,ht2]

/-- Curve comparison for graph node #dV3-phi (arXiv v1 L.1846): all
lower-jet corrections to the weighted transport variable have the same three
admissible powers as I3. The coefficient precedes both coordinates. -/
theorem scalarThird_correction_weights (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    X^(-1/2:ℝ)*(X^(q+2)+Y^(2*N-1))*(X^(2*q+2)+X^(-1/2:ℝ)*Y^(N-2)) +
      X^(-1/2:ℝ)*(X^(2*q+3)+X^(q+2)*Y^(N-1)*m^(-1/2:ℝ)+Y^(2*N-2))*(X^(q+1)+X^(-1/2:ℝ)*Y^(N-1)) +
      X^(-3/2:ℝ)*(X^(q+2)+Y^(2*N-1))^2*(X^(q+1)+X^(-1/2:ℝ)*Y^(N-1)) ≤ 18*(1+K)^(6*N)*(X ^ (3*q+7/2) + Y ^ (2*N-3) * m ^ (-1 : ℝ) + X ^ (q+3/2) * Y ^ (N-2) * m ^ (-1/2 : ℝ)) := by
  intro q
  have e0 := scalarThird_correction_term_0 N hN hX hX1 hY hm hmX hK hcurve
  have e1 := scalarThird_correction_term_1 N hN hX hX1 hY hm hmX hK hcurve
  have e2 := scalarThird_correction_term_2 N hN hX hX1 hY hm hmX hK hcurve
  have e3 := scalarThird_correction_term_3 N hN hX hX1 hY hm hmX hK hcurve
  have e4 := scalarThird_correction_term_4 N hN hX hX1 hY hm hmX hK hcurve
  have e5 := scalarThird_correction_term_5 N hN hX hX1 hY hm hmX hK hcurve
  have e6 := scalarThird_correction_term_6 N hN hX hX1 hY hm hmX hK hcurve
  have e7 := scalarThird_correction_term_7 N hN hX hX1 hY hm hmX hK hcurve
  have e8 := scalarThird_correction_term_8 N hN hX hX1 hY hm hmX hK hcurve
  have e9 := scalarThird_correction_term_9 N hN hX hX1 hY hm hmX hK hcurve
  have e10 := scalarThird_correction_term_10 N hN hX hX1 hY hm hmX hK hcurve
  have e11 := scalarThird_correction_term_11 N hN hX hX1 hY hm hmX hK hcurve
  have e12 := scalarThird_correction_term_12 N hN hX hX1 hY hm hmX hK hcurve
  have e13 := scalarThird_correction_term_13 N hN hX hX1 hY hm hmX hK hcurve
  have e14 := scalarThird_correction_term_14 N hN hX hX1 hY hm hmX hK hcurve
  have e15 := scalarThird_correction_term_15 N hN hX hX1 hY hm hmX hK hcurve
  have e16 := scalarThird_correction_term_16 N hN hX hX1 hY hm hmX hK hcurve
  have e17 := scalarThird_correction_term_17 N hN hX hX1 hY hm hmX hK hcurve
  calc
    _ = (X ^ (((-1 / 2 : ℝ) + (2 + q) + (2 + (2 * q))) : ℝ) * Y ^ ((0 + 0 + 0) : ℝ) * m ^ ((0 + 0 + 0) : ℝ)) +
        (X ^ (((-1 / 2 : ℝ) + (2 + q) + (-1 / 2 : ℝ)) : ℝ) * Y ^ ((0 + 0 + ((-2) + N)) : ℝ) * m ^ ((0 + 0 + 0) : ℝ)) +
        (X ^ (((-1 / 2 : ℝ) + 0 + (2 + (2 * q))) : ℝ) * Y ^ ((0 + ((-1) + (2 * N)) + 0) : ℝ) * m ^ ((0 + 0 + 0) : ℝ)) +
        (X ^ (((-1 / 2 : ℝ) + 0 + (-1 / 2 : ℝ)) : ℝ) * Y ^ ((0 + ((-1) + (2 * N)) + ((-2) + N)) : ℝ) * m ^ ((0 + 0 + 0) : ℝ)) +
        (X ^ (((-1 / 2 : ℝ) + (3 + (2 * q)) + (1 + q)) : ℝ) * Y ^ ((0 + 0 + 0) : ℝ) * m ^ ((0 + 0 + 0) : ℝ)) +
        (X ^ (((-1 / 2 : ℝ) + (3 + (2 * q)) + (-1 / 2 : ℝ)) : ℝ) * Y ^ ((0 + 0 + ((-1) + N)) : ℝ) * m ^ ((0 + 0 + 0) : ℝ)) +
        (X ^ (((-1 / 2 : ℝ) + (2 + q) + (1 + q)) : ℝ) * Y ^ ((0 + ((-1) + N) + 0) : ℝ) * m ^ ((0 + (-1 / 2 : ℝ) + 0) : ℝ)) +
        (X ^ (((-1 / 2 : ℝ) + (2 + q) + (-1 / 2 : ℝ)) : ℝ) * Y ^ ((0 + ((-1) + N) + ((-1) + N)) : ℝ) * m ^ ((0 + (-1 / 2 : ℝ) + 0) : ℝ)) +
        (X ^ (((-1 / 2 : ℝ) + 0 + (1 + q)) : ℝ) * Y ^ ((0 + ((-2) + (2 * N)) + 0) : ℝ) * m ^ ((0 + 0 + 0) : ℝ)) +
        (X ^ (((-1 / 2 : ℝ) + 0 + (-1 / 2 : ℝ)) : ℝ) * Y ^ ((0 + ((-2) + (2 * N)) + ((-1) + N)) : ℝ) * m ^ ((0 + 0 + 0) : ℝ)) +
        (X ^ (((-3 / 2 : ℝ) + (2 + q) + (2 + q) + (1 + q)) : ℝ) * Y ^ ((0 + 0 + 0 + 0) : ℝ) * m ^ ((0 + 0 + 0 + 0) : ℝ)) +
        (X ^ (((-3 / 2 : ℝ) + (2 + q) + (2 + q) + (-1 / 2 : ℝ)) : ℝ) * Y ^ ((0 + 0 + 0 + ((-1) + N)) : ℝ) * m ^ ((0 + 0 + 0 + 0) : ℝ)) +
        (X ^ (((-3 / 2 : ℝ) + (2 + q) + 0 + (1 + q)) : ℝ) * Y ^ ((0 + 0 + ((-1) + (2 * N)) + 0) : ℝ) * m ^ ((0 + 0 + 0 + 0) : ℝ)) +
        (X ^ (((-3 / 2 : ℝ) + (2 + q) + 0 + (-1 / 2 : ℝ)) : ℝ) * Y ^ ((0 + 0 + ((-1) + (2 * N)) + ((-1) + N)) : ℝ) * m ^ ((0 + 0 + 0 + 0) : ℝ)) +
        (X ^ (((-3 / 2 : ℝ) + 0 + (2 + q) + (1 + q)) : ℝ) * Y ^ ((0 + ((-1) + (2 * N)) + 0 + 0) : ℝ) * m ^ ((0 + 0 + 0 + 0) : ℝ)) +
        (X ^ (((-3 / 2 : ℝ) + 0 + (2 + q) + (-1 / 2 : ℝ)) : ℝ) * Y ^ ((0 + ((-1) + (2 * N)) + 0 + ((-1) + N)) : ℝ) * m ^ ((0 + 0 + 0 + 0) : ℝ)) +
        (X ^ (((-3 / 2 : ℝ) + 0 + 0 + (1 + q)) : ℝ) * Y ^ ((0 + ((-1) + (2 * N)) + ((-1) + (2 * N)) + 0) : ℝ) * m ^ ((0 + 0 + 0 + 0) : ℝ)) +
        (X ^ (((-3 / 2 : ℝ) + 0 + 0 + (-1 / 2 : ℝ)) : ℝ) * Y ^ ((0 + ((-1) + (2 * N)) + ((-1) + (2 * N)) + ((-1) + N)) : ℝ) * m ^ ((0 + 0 + 0 + 0) : ℝ)) := by
      simp only [sub_eq_add_neg,Real.rpow_add hX,Real.rpow_add hY,Real.rpow_add hm,
        Real.rpow_zero,Real.rpow_one,one_mul,mul_one]
      ring
    _ ≤ (1+K)^(6*N)*(X ^ (3*q+7/2) + Y ^ (2*N-3) * m ^ (-1 : ℝ) + X ^ (q+3/2) * Y ^ (N-2) * m ^ (-1/2 : ℝ)) + (1+K)^(6*N)*(X ^ (3*q+7/2) + Y ^ (2*N-3) * m ^ (-1 : ℝ) + X ^ (q+3/2) * Y ^ (N-2) * m ^ (-1/2 : ℝ)) + (1+K)^(6*N)*(X ^ (3*q+7/2) + Y ^ (2*N-3) * m ^ (-1 : ℝ) + X ^ (q+3/2) * Y ^ (N-2) * m ^ (-1/2 : ℝ)) + (1+K)^(6*N)*(X ^ (3*q+7/2) + Y ^ (2*N-3) * m ^ (-1 : ℝ) + X ^ (q+3/2) * Y ^ (N-2) * m ^ (-1/2 : ℝ)) + (1+K)^(6*N)*(X ^ (3*q+7/2) + Y ^ (2*N-3) * m ^ (-1 : ℝ) + X ^ (q+3/2) * Y ^ (N-2) * m ^ (-1/2 : ℝ)) + (1+K)^(6*N)*(X ^ (3*q+7/2) + Y ^ (2*N-3) * m ^ (-1 : ℝ) + X ^ (q+3/2) * Y ^ (N-2) * m ^ (-1/2 : ℝ)) + (1+K)^(6*N)*(X ^ (3*q+7/2) + Y ^ (2*N-3) * m ^ (-1 : ℝ) + X ^ (q+3/2) * Y ^ (N-2) * m ^ (-1/2 : ℝ)) + (1+K)^(6*N)*(X ^ (3*q+7/2) + Y ^ (2*N-3) * m ^ (-1 : ℝ) + X ^ (q+3/2) * Y ^ (N-2) * m ^ (-1/2 : ℝ)) + (1+K)^(6*N)*(X ^ (3*q+7/2) + Y ^ (2*N-3) * m ^ (-1 : ℝ) + X ^ (q+3/2) * Y ^ (N-2) * m ^ (-1/2 : ℝ)) + (1+K)^(6*N)*(X ^ (3*q+7/2) + Y ^ (2*N-3) * m ^ (-1 : ℝ) + X ^ (q+3/2) * Y ^ (N-2) * m ^ (-1/2 : ℝ)) + (1+K)^(6*N)*(X ^ (3*q+7/2) + Y ^ (2*N-3) * m ^ (-1 : ℝ) + X ^ (q+3/2) * Y ^ (N-2) * m ^ (-1/2 : ℝ)) + (1+K)^(6*N)*(X ^ (3*q+7/2) + Y ^ (2*N-3) * m ^ (-1 : ℝ) + X ^ (q+3/2) * Y ^ (N-2) * m ^ (-1/2 : ℝ)) + (1+K)^(6*N)*(X ^ (3*q+7/2) + Y ^ (2*N-3) * m ^ (-1 : ℝ) + X ^ (q+3/2) * Y ^ (N-2) * m ^ (-1/2 : ℝ)) + (1+K)^(6*N)*(X ^ (3*q+7/2) + Y ^ (2*N-3) * m ^ (-1 : ℝ) + X ^ (q+3/2) * Y ^ (N-2) * m ^ (-1/2 : ℝ)) + (1+K)^(6*N)*(X ^ (3*q+7/2) + Y ^ (2*N-3) * m ^ (-1 : ℝ) + X ^ (q+3/2) * Y ^ (N-2) * m ^ (-1/2 : ℝ)) + (1+K)^(6*N)*(X ^ (3*q+7/2) + Y ^ (2*N-3) * m ^ (-1 : ℝ) + X ^ (q+3/2) * Y ^ (N-2) * m ^ (-1/2 : ℝ)) + (1+K)^(6*N)*(X ^ (3*q+7/2) + Y ^ (2*N-3) * m ^ (-1 : ℝ) + X ^ (q+3/2) * Y ^ (N-2) * m ^ (-1/2 : ℝ)) + (1+K)^(6*N)*(X ^ (3*q+7/2) + Y ^ (2*N-3) * m ^ (-1 : ℝ) + X ^ (q+3/2) * Y ^ (N-2) * m ^ (-1/2 : ℝ)) := by
      exact (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add e0 e1) e2) e3) e4) e5) e6) e7) e8) e9) e10) e11) e12) e13) e14) e15) e16) e17)
    _ = _ := by ring

end CriticalCollapse.RiiOwnerC
