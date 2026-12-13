module

public import CriticalCollapse.Proofs.RiiOwnerC.MonomialComparison

@[expose] public section

namespace CriticalCollapse.RiiOwnerC

/-- Curve comparison in #dV3-phi, arXiv v1 L.1843--1788: the intermediate
Y^(2n-3)/m error is absorbed in the printed matching-trace power Y^(n-3),
with a coefficient chosen before the point. -/
theorem scalarThird_curve_error_bound (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K*m^((6*N-1)/(4*N^2))) :
    Y^(2*N-3)*m^(-1:ℝ) ≤ (1+K)^N*Y^(N-3) := by
  let β := (6*N-1)/(4*N^2)
  have he : 0 ≤ β*N-1 := by
    dsimp [β]
    have hN0 : N ≠ 0 := by linarith
    have hid : (6*N-1)/(4*N^2)*N-1 = (2*N-1)/(4*N) := by field_simp; ring
    rw [hid]
    exact div_nonneg (by linarith) (by positivity)
  have H := monomial_le_common (a:=0) (b:=2*N-3) (d:=(-1))
    (A:=0) (B:=N-3) (D:=0) (L:=N) hX hX1 hY hm hmX hK hcurve
    (by linarith) (by convert he using 1; ring)
    (by convert he using 1; ring) (by linarith)
  simpa only [Real.rpow_zero,one_mul,mul_one] using H

/-- Algebraic reconstruction in #dV3-phi, arXiv v1 L.1840--1788:
the proved weighted-jet identity, transport integral and lower-jet correction
estimates combine into exactly the three printed powers. This is an analytic
assembly helper; the matching-curve estimate remains a Region I obligation. -/
theorem scalarThird_reconstruction_bound (N : ℝ) (hN : 4 ≤ N)
    {X Y m K f trace integral correction Ct Ci Cg : ℝ}
    (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y) (hm : 0 < m)
    (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K*m^((6*N-1)/(4*N^2)))
    (hCt : 0 ≤ Ct) (hCi : 0 ≤ Ci) (hCg : 0 ≤ Cg)
    (hid : f = trace-integral-correction)
    (ht : |trace| ≤ Ct*Y^(N-3))
    (hi : let q := (2*N-1)/(2*N); |integral| ≤ Ci*
      (X^(3*q+7/2)+Y^(2*N-3)*m^(-1:ℝ)+X^(q+3/2)*Y^(N-2)*m^(-1/2:ℝ)))
    (hg : let q := (2*N-1)/(2*N); |correction| ≤ Cg*
      (X^(3*q+7/2)+Y^(2*N-3)*m^(-1:ℝ)+X^(q+3/2)*Y^(N-2)*m^(-1/2:ℝ))) :
    let q := (2*N-1)/(2*N)
    |f| ≤ (Ct+Ci+Cg)*(1+(1+K)^N)*
      (X^(3*q+7/2)+Y^(N-3)+X^(q+3/2)*Y^(N-2)*m^(-1/2:ℝ)) := by
  intro q
  let S := X^(3*q+7/2)+Y^(N-3)+X^(q+3/2)*Y^(N-2)*m^(-1/2:ℝ)
  let W := (1+K)^N
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have he := scalarThird_curve_error_bound N hN hX hX1 hY hm hmX hK hcurve
  have htrace : Y^(N-3) ≤ S := by
    dsimp [S]
    linarith only [Real.rpow_nonneg hX.le (3*q+7/2),
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hX.le (q+3/2))
        (Real.rpow_nonneg hY.le (N-2))) (Real.rpow_nonneg hm.le (-1/2))]
  have hweights : X^(3*q+7/2)+Y^(2*N-3)*m^(-1:ℝ)+X^(q+3/2)*Y^(N-2)*m^(-1/2:ℝ) ≤
      (1+W)*S := by
    have hwtrace := mul_le_mul_of_nonneg_left htrace hW
    dsimp only [S,W] at hwtrace
    dsimp only [S,W]
    linarith only [he,hwtrace,Real.rpow_nonneg hY.le (N-3)]
  have htraceW : Y^(N-3) ≤ (1+W)*S := by
    nlinarith only [htrace,mul_nonneg hW hS]
  rw [hid]
  have h1 := abs_sub (trace-integral) correction
  have h2 := abs_sub trace integral
  have H : |trace-integral-correction| ≤
      Ct*((1+W)*S)+Ci*((1+W)*S)+Cg*((1+W)*S) := by
    have ht' := ht.trans (mul_le_mul_of_nonneg_left htraceW hCt)
    have hi' := hi.trans (mul_le_mul_of_nonneg_left hweights hCi)
    have hg' := hg.trans (mul_le_mul_of_nonneg_left hweights hCg)
    linarith only [h1,h2,ht',hi',hg']
  apply H.trans_eq
  dsimp only [W,S]
  ring

end CriticalCollapse.RiiOwnerC
