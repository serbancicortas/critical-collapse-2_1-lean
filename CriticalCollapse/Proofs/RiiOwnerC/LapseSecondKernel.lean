module

public import CriticalCollapse.Proofs.RiiOwnerC.PowerKernelIntegral

@[expose] public section

namespace CriticalCollapse.RiiOwnerC

open Set MeasureTheory

/-- One source monomial from arXiv v1 L.1813. -/
private theorem lapseSecond_kernel_term_0 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    (∫ x in m..X, x ^ ((1 + (2 * q)) : ℝ) * Y ^ (0 : ℝ) * m ^ (0 : ℝ)) ≤ 8*(1+K)^(2*N)*(X^(2*q+2)+Y^(N-2)*m^(-1/2:ℝ)) := by
  intro q
  let beta := (6*N-1)/(4*N^2)
  have hz : 0 ≤ N-4 := by linarith
  have hN0 : N ≠ 0 := by linarith
  have hq : 7/8 ≤ q := by
    dsimp [q]
    rw [le_div_iff₀ (by positivity : (0:ℝ) < 2*N)]
    linarith only [hN]
  have hp := monomial_integral_upper (a := (1 + (2 * q))) (b := 0) (d := 0)
    hm hmX hY.le (by linarith only [hq])
  rw [show ((1 + (2 * q)):ℝ)+1 = ((2 + (2 * q)):ℝ) by ring] at hp
  have hb : (0:ℝ) ≤ 0 := by linarith only [hN]
  have he : 0 ≤ beta*(0-0)+0-0 := by
    have hid : beta*(0-0)+0-0 = 0/1 := by
      dsimp [beta,q]
      field_simp
      ring
    rw [hid]
    positivity
  have ha : 0 ≤ (2 + (2 * q))+(beta*(0-0)+0-0)-(2 + (2 * q)) := by
    have hid : (2 + (2 * q))+(beta*(0-0)+0-0)-(2 + (2 * q)) = 0/1 := by
      dsimp [beta,q]
      field_simp
      ring
    rw [hid]
    positivity
  have HH := monomial_le_common (a := (2 + (2 * q))) (b := 0) (d := 0)
    (A := (2 + (2 * q))) (B := 0) (D := 0) (L := 2*N)
    hX hX1 hY hm hmX hK hcurve hb he (by linarith only [ha]) (by linarith only [hN])
  have ht : X ^ ((2 + (2 * q)) : ℝ) * Y ^ (0 : ℝ) * m ^ (0 : ℝ) ≤ (1+K)^(2*N)*(X^(2*q+2)+Y^(N-2)*m^(-1/2:ℝ)) := by
    apply HH.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simp only [Real.rpow_zero, mul_one]
    have ht0 : 0 ≤ X^(2*q+2) := by positivity
    have ht1 : 0 ≤ Y^(N-2)*m^(-1/2:ℝ) := by positivity
    ring_nf at ht0 ht1 ⊢
    linarith only [ht0,ht1]
  
  apply hp.trans
  have H := mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 8)
  convert H using 1
  ring

/-- One source monomial from arXiv v1 L.1813. -/
private theorem lapseSecond_kernel_term_1 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    (∫ x in m..X, x ^ (q : ℝ) * Y ^ (((-1) + N) : ℝ) * m ^ ((-1 / 2 : ℝ) : ℝ)) ≤ 8*(1+K)^(2*N)*(X^(2*q+2)+Y^(N-2)*m^(-1/2:ℝ)) := by
  intro q
  let beta := (6*N-1)/(4*N^2)
  have hz : 0 ≤ N-4 := by linarith
  have hN0 : N ≠ 0 := by linarith
  have hq : 7/8 ≤ q := by
    dsimp [q]
    rw [le_div_iff₀ (by positivity : (0:ℝ) < 2*N)]
    linarith only [hN]
  have hp := monomial_integral_upper (a := q) (b := ((-1) + N)) (d := (-1 / 2 : ℝ))
    hm hmX hY.le (by linarith only [hq])
  rw [show (q:ℝ)+1 = ((1 + q):ℝ) by ring] at hp
  have hb : (((-2) + N):ℝ) ≤ ((-1) + N) := by linarith only [hN]
  have he : 0 ≤ beta*(((-1) + N)-((-2) + N))+(-1 / 2 : ℝ)-(-1 / 2 : ℝ) := by
    have hid : beta*(((-1) + N)-((-2) + N))+(-1 / 2 : ℝ)-(-1 / 2 : ℝ) = (23 + (6 * (N-4)))/(4 * (N ^ 2)) := by
      dsimp [beta,q]
      field_simp
      ring
    rw [hid]
    positivity
  have ha : 0 ≤ (1 + q)+(beta*(((-1) + N)-((-2) + N))+(-1 / 2 : ℝ)-(-1 / 2 : ℝ))-0 := by
    have hid : (1 + q)+(beta*(((-1) + N)-((-2) + N))+(-1 / 2 : ℝ)-(-1 / 2 : ℝ))-0 = (143 + (8 * ((N-4) ^ 2)) + (68 * (N-4)))/(4 * (N ^ 2)) := by
      dsimp [beta,q]
      field_simp
      ring
    rw [hid]
    positivity
  have HH := monomial_le_common (a := (1 + q)) (b := ((-1) + N)) (d := (-1 / 2 : ℝ))
    (A := 0) (B := ((-2) + N)) (D := (-1 / 2 : ℝ)) (L := 2*N)
    hX hX1 hY hm hmX hK hcurve hb he (by linarith only [ha]) (by linarith only [hN])
  have ht : X ^ ((1 + q) : ℝ) * Y ^ (((-1) + N) : ℝ) * m ^ ((-1 / 2 : ℝ) : ℝ) ≤ (1+K)^(2*N)*(X^(2*q+2)+Y^(N-2)*m^(-1/2:ℝ)) := by
    apply HH.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simp only [Real.rpow_zero, one_mul]
    have ht0 : 0 ≤ X^(2*q+2) := by positivity
    have ht1 : 0 ≤ Y^(N-2)*m^(-1/2:ℝ) := by positivity
    ring_nf at ht0 ht1 ⊢
    linarith only [ht0,ht1]
  
  apply hp.trans
  have H := mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 8)
  convert H using 1
  ring

/-- One source monomial from arXiv v1 L.1813. -/
private theorem lapseSecond_kernel_term_2 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    (∫ x in m..X, x ^ ((-2) : ℝ) * Y ^ (((-2) + (2 * N)) : ℝ) * m ^ (0 : ℝ)) ≤ 8*(1+K)^(2*N)*(X^(2*q+2)+Y^(N-2)*m^(-1/2:ℝ)) := by
  intro q
  let beta := (6*N-1)/(4*N^2)
  have hz : 0 ≤ N-4 := by linarith
  have hN0 : N ≠ 0 := by linarith
  have hq : 7/8 ≤ q := by
    dsimp [q]
    rw [le_div_iff₀ (by positivity : (0:ℝ) < 2*N)]
    linarith only [hN]
  have hp := monomial_integral_lower (a := (-2)) (b := ((-2) + (2 * N))) (d := 0)
    hm hmX hY.le (by norm_num)
  rw [show ((-2):ℝ)+1+0 = ((-1):ℝ) by ring] at hp
  have hb : (((-2) + N):ℝ) ≤ ((-2) + (2 * N)) := by linarith only [hN]
  have he : 0 ≤ beta*(((-2) + (2 * N))-((-2) + N))+(-1)-(-1 / 2 : ℝ) := by
    have hid : beta*(((-2) + (2 * N))-((-2) + N))+(-1)-(-1 / 2 : ℝ) = (15 + (4 * (N-4)))/(4 * N) := by
      dsimp [beta,q]
      field_simp
      ring
    rw [hid]
    positivity
  have ha : 0 ≤ 0+(beta*(((-2) + (2 * N))-((-2) + N))+(-1)-(-1 / 2 : ℝ))-0 := by
    have hid : 0+(beta*(((-2) + (2 * N))-((-2) + N))+(-1)-(-1 / 2 : ℝ))-0 = (15 + (4 * (N-4)))/(4 * N) := by
      dsimp [beta,q]
      field_simp
      ring
    rw [hid]
    positivity
  have HH := monomial_le_common (a := 0) (b := ((-2) + (2 * N))) (d := (-1))
    (A := 0) (B := ((-2) + N)) (D := (-1 / 2 : ℝ)) (L := 2*N)
    hX hX1 hY hm hmX hK hcurve hb he (by linarith only [ha]) (by linarith only [hN])
  have ht : X ^ (0 : ℝ) * Y ^ (((-2) + (2 * N)) : ℝ) * m ^ ((-1) : ℝ) ≤ (1+K)^(2*N)*(X^(2*q+2)+Y^(N-2)*m^(-1/2:ℝ)) := by
    apply HH.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simp only [Real.rpow_zero, one_mul]
    have ht0 : 0 ≤ X^(2*q+2) := by positivity
    have ht1 : 0 ≤ Y^(N-2)*m^(-1/2:ℝ) := by positivity
    ring_nf at ht0 ht1 ⊢
    linarith only [ht0,ht1]
  simp only [Real.rpow_zero,one_mul] at ht
  apply hp.trans
  have H := mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 8)
  convert H using 1
  ring

/-- One source monomial from arXiv v1 L.1813. -/
private theorem lapseSecond_kernel_term_3 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    (∫ x in m..X, x ^ (((-1 / 2 : ℝ) + q) : ℝ) * Y ^ (((-1) + N) : ℝ) * m ^ (0 : ℝ)) ≤ 8*(1+K)^(2*N)*(X^(2*q+2)+Y^(N-2)*m^(-1/2:ℝ)) := by
  intro q
  let beta := (6*N-1)/(4*N^2)
  have hz : 0 ≤ N-4 := by linarith
  have hN0 : N ≠ 0 := by linarith
  have hq : 7/8 ≤ q := by
    dsimp [q]
    rw [le_div_iff₀ (by positivity : (0:ℝ) < 2*N)]
    linarith only [hN]
  have hp := monomial_integral_upper (a := ((-1 / 2 : ℝ) + q)) (b := ((-1) + N)) (d := 0)
    hm hmX hY.le (by linarith only [hq])
  rw [show (((-1 / 2 : ℝ) + q):ℝ)+1 = (((1 / 2 : ℝ) + q):ℝ) by ring] at hp
  have hb : (((-2) + N):ℝ) ≤ ((-1) + N) := by linarith only [hN]
  have he : 0 ≤ beta*(((-1) + N)-((-2) + N))+0-(-1 / 2 : ℝ) := by
    have hid : beta*(((-1) + N)-((-2) + N))+0-(-1 / 2 : ℝ) = (55 + (2 * ((N-4) ^ 2)) + (22 * (N-4)))/(4 * (N ^ 2)) := by
      dsimp [beta,q]
      field_simp
      ring
    rw [hid]
    positivity
  have ha : 0 ≤ ((1 / 2 : ℝ) + q)+(beta*(((-1) + N)-((-2) + N))+0-(-1 / 2 : ℝ))-0 := by
    have hid : ((1 / 2 : ℝ) + q)+(beta*(((-1) + N)-((-2) + N))+0-(-1 / 2 : ℝ))-0 = (143 + (8 * ((N-4) ^ 2)) + (68 * (N-4)))/(4 * (N ^ 2)) := by
      dsimp [beta,q]
      field_simp
      ring
    rw [hid]
    positivity
  have HH := monomial_le_common (a := ((1 / 2 : ℝ) + q)) (b := ((-1) + N)) (d := 0)
    (A := 0) (B := ((-2) + N)) (D := (-1 / 2 : ℝ)) (L := 2*N)
    hX hX1 hY hm hmX hK hcurve hb he (by linarith only [ha]) (by linarith only [hN])
  have ht : X ^ (((1 / 2 : ℝ) + q) : ℝ) * Y ^ (((-1) + N) : ℝ) * m ^ (0 : ℝ) ≤ (1+K)^(2*N)*(X^(2*q+2)+Y^(N-2)*m^(-1/2:ℝ)) := by
    apply HH.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simp only [Real.rpow_zero, one_mul]
    have ht0 : 0 ≤ X^(2*q+2) := by positivity
    have ht1 : 0 ≤ Y^(N-2)*m^(-1/2:ℝ) := by positivity
    ring_nf at ht0 ht1 ⊢
    linarith only [ht0,ht1]
  
  apply hp.trans
  have H := mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 8)
  convert H using 1
  ring

/-- One source monomial from arXiv v1 L.1813. -/
private theorem lapseSecond_kernel_term_4 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    (∫ x in m..X, x ^ ((-3 / 2 : ℝ) : ℝ) * Y ^ (((-2) + N) : ℝ) * m ^ (0 : ℝ)) ≤ 8*(1+K)^(2*N)*(X^(2*q+2)+Y^(N-2)*m^(-1/2:ℝ)) := by
  intro q
  let beta := (6*N-1)/(4*N^2)
  have hz : 0 ≤ N-4 := by linarith
  have hN0 : N ≠ 0 := by linarith
  have hq : 7/8 ≤ q := by
    dsimp [q]
    rw [le_div_iff₀ (by positivity : (0:ℝ) < 2*N)]
    linarith only [hN]
  have hp := monomial_integral_lower (a := (-3 / 2 : ℝ)) (b := ((-2) + N)) (d := 0)
    hm hmX hY.le (by norm_num)
  rw [show ((-3 / 2 : ℝ):ℝ)+1+0 = ((-1 / 2 : ℝ):ℝ) by ring] at hp
  have hb : (((-2) + N):ℝ) ≤ ((-2) + N) := by linarith only [hN]
  have he : 0 ≤ beta*(((-2) + N)-((-2) + N))+(-1 / 2 : ℝ)-(-1 / 2 : ℝ) := by
    have hid : beta*(((-2) + N)-((-2) + N))+(-1 / 2 : ℝ)-(-1 / 2 : ℝ) = 0/1 := by
      dsimp [beta,q]
      field_simp
      ring
    rw [hid]
    positivity
  have ha : 0 ≤ 0+(beta*(((-2) + N)-((-2) + N))+(-1 / 2 : ℝ)-(-1 / 2 : ℝ))-0 := by
    have hid : 0+(beta*(((-2) + N)-((-2) + N))+(-1 / 2 : ℝ)-(-1 / 2 : ℝ))-0 = 0/1 := by
      dsimp [beta,q]
      field_simp
      ring
    rw [hid]
    positivity
  have HH := monomial_le_common (a := 0) (b := ((-2) + N)) (d := (-1 / 2 : ℝ))
    (A := 0) (B := ((-2) + N)) (D := (-1 / 2 : ℝ)) (L := 2*N)
    hX hX1 hY hm hmX hK hcurve hb he (by linarith only [ha]) (by linarith only [hN])
  have ht : X ^ (0 : ℝ) * Y ^ (((-2) + N) : ℝ) * m ^ ((-1 / 2 : ℝ) : ℝ) ≤ (1+K)^(2*N)*(X^(2*q+2)+Y^(N-2)*m^(-1/2:ℝ)) := by
    apply HH.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simp only [Real.rpow_zero, one_mul]
    have ht0 : 0 ≤ X^(2*q+2) := by positivity
    have ht1 : 0 ≤ Y^(N-2)*m^(-1/2:ℝ) := by positivity
    ring_nf at ht0 ht1 ⊢
    linarith only [ht0,ht1]
  simp only [Real.rpow_zero,one_mul] at ht
  apply hp.trans
  have H := mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 8)
  convert H using 1
  ring

/-- Quantitative integration for graph node #lapse-second-derivatives
(arXiv v1 L.1811--1754): all differentiated lapse-source weights integrate to
the exact two printed powers, with a parameter-only explicit coefficient. -/
theorem lapseSecond_kernel_integral (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    (∫ x in m..X, 1*(x ^ ((1 + (2 * q)) : ℝ) * Y ^ (0 : ℝ) * m ^ (0 : ℝ)) +
      1*(x ^ (q : ℝ) * Y ^ (((-1) + N) : ℝ) * m ^ ((-1 / 2 : ℝ) : ℝ)) +
      1*(x ^ ((-2) : ℝ) * Y ^ (((-2) + (2 * N)) : ℝ) * m ^ (0 : ℝ)) +
      2*(x ^ (((-1 / 2 : ℝ) + q) : ℝ) * Y ^ (((-1) + N) : ℝ) * m ^ (0 : ℝ)) +
      1*(x ^ ((-3 / 2 : ℝ) : ℝ) * Y ^ (((-2) + N) : ℝ) * m ^ (0 : ℝ))) ≤ 48*(1+K)^(2*N)*(X^(2*q+2)+Y^(N-2)*m^(-1/2:ℝ)) := by
  intro q
  have hi (a b d : ℝ) : IntervalIntegrable (fun x => x^a*Y^b*m^d) volume m X := by
    apply ContinuousOn.intervalIntegrable
    apply ((continuous_id.continuousOn.rpow_const (fun x hx => Or.inl ?_)).mul continuousOn_const).mul continuousOn_const
    rw [uIcc_of_le hmX] at hx
    exact (hm.trans_le hx.1).ne'
  have e0 := lapseSecond_kernel_term_0 N hN hX hX1 hY hm hmX hK hcurve
  have e1 := lapseSecond_kernel_term_1 N hN hX hX1 hY hm hmX hK hcurve
  have e2 := lapseSecond_kernel_term_2 N hN hX hX1 hY hm hmX hK hcurve
  have e3 := lapseSecond_kernel_term_3 N hN hX hX1 hY hm hmX hK hcurve
  have e4 := lapseSecond_kernel_term_4 N hN hX hX1 hY hm hmX hK hcurve
  rw [intervalIntegral.integral_add (((((hi (1 + (2 * q)) 0 0).const_mul 1).add ((hi q ((-1) + N) (-1 / 2 : ℝ)).const_mul 1)).add ((hi (-2) ((-2) + (2 * N)) 0).const_mul 1)).add ((hi ((-1 / 2 : ℝ) + q) ((-1) + N) 0).const_mul 2)) ((hi (-3 / 2 : ℝ) ((-2) + N) 0).const_mul 1)]
  rw [intervalIntegral.integral_add ((((hi (1 + (2 * q)) 0 0).const_mul 1).add ((hi q ((-1) + N) (-1 / 2 : ℝ)).const_mul 1)).add ((hi (-2) ((-2) + (2 * N)) 0).const_mul 1)) ((hi ((-1 / 2 : ℝ) + q) ((-1) + N) 0).const_mul 2)]
  rw [intervalIntegral.integral_add (((hi (1 + (2 * q)) 0 0).const_mul 1).add ((hi q ((-1) + N) (-1 / 2 : ℝ)).const_mul 1)) ((hi (-2) ((-2) + (2 * N)) 0).const_mul 1)]
  rw [intervalIntegral.integral_add ((hi (1 + (2 * q)) 0 0).const_mul 1) ((hi q ((-1) + N) (-1 / 2 : ℝ)).const_mul 1)]
  simp only [intervalIntegral.integral_const_mul]
  calc
    _ ≤ 1*(8*(1+K)^(2*N)*(X^(2*q+2)+Y^(N-2)*m^(-1/2:ℝ))) + 1*(8*(1+K)^(2*N)*(X^(2*q+2)+Y^(N-2)*m^(-1/2:ℝ))) + 1*(8*(1+K)^(2*N)*(X^(2*q+2)+Y^(N-2)*m^(-1/2:ℝ))) + 2*(8*(1+K)^(2*N)*(X^(2*q+2)+Y^(N-2)*m^(-1/2:ℝ))) + 1*(8*(1+K)^(2*N)*(X^(2*q+2)+Y^(N-2)*m^(-1/2:ℝ))) := by
      exact (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left e0 (by norm_num : (0:ℝ) ≤ 1)) (mul_le_mul_of_nonneg_left e1 (by norm_num : (0:ℝ) ≤ 1))) (mul_le_mul_of_nonneg_left e2 (by norm_num : (0:ℝ) ≤ 1))) (mul_le_mul_of_nonneg_left e3 (by norm_num : (0:ℝ) ≤ 2))) (mul_le_mul_of_nonneg_left e4 (by norm_num : (0:ℝ) ≤ 1)))
    _ = _ := by ring

end CriticalCollapse.RiiOwnerC
