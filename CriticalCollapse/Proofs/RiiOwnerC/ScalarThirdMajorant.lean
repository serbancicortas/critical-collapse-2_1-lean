module

public import CriticalCollapse.Proofs.RiiOwnerC.MonomialComparison

@[expose] public section

namespace CriticalCollapse.RiiOwnerC

open Set MeasureTheory

/-- Uniform pointwise majorant for graph node RII-D3PHI (RII-MAIN-GAPS
7.4): every source monomial has a nonnegative effective incoming exponent.
The resulting constant is integrable on the entire finite incoming interval. -/
theorem scalarThird_kernel_bound (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    X ^ (-7/2 : ℝ) * (X^(q+2)+Y^(2*N-1))^3 +
        3*X^(-5/2:ℝ)*(X^(q+2)+Y^(2*N-1))*
          (X^(2*q+3)+X^(q+2)*Y^(N-1)*m^(-1/2:ℝ)+Y^(2*N-2)) +
        X^(-3/2:ℝ)*(X^(q+2)+Y^(2*N-1))^2*(X^q+Y^(N-1)*X^(-3/2:ℝ)) +
        X^(-3/2:ℝ)*(X^(3*q+4)+X^(q+2)*Y^(N-2)*m^(-1/2:ℝ)+Y^(2*N-3)) +
        2*X^(-1/2:ℝ)*(X^(2*q+3)+X^(q+2)*Y^(N-1)*m^(-1/2:ℝ)+Y^(2*N-2))*
          (X^q+Y^(N-1)*X^(-3/2:ℝ)) +
        X^(-1/2:ℝ)*(X^(q+2)+Y^(2*N-1))*(X^(2*q+1)+Y^(N-2)*X^(-3/2:ℝ)) ≤ 53 * (1+K)^(6*N) := by
  intro q
  let beta := (6*N-1)/(4*N^2)
  have hq : 7/8 ≤ q := by
    dsimp [q]
    rw [le_div_iff₀ (by positivity : (0:ℝ) < 2*N)]
    linarith only [hN]
  have hbeta : 0 < beta := by
    dsimp [beta]
    exact div_pos (by linarith only [hN]) (by positivity)
  have hbhalf : beta ≤ 1/2 := by
    dsimp [beta]
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 4*N^2)]
    nlinarith only [sq_nonneg (N-4), hN]
  have hNB : 1 ≤ (N-1)*beta := by
    dsimp [beta]
    rw [← mul_div_assoc, le_div_iff₀ (by positivity : (0:ℝ) < 4*N^2)]
    nlinarith only [mul_nonneg (by linarith : 0 ≤ N-4) (by linarith : 0 ≤ 2*N+1)]
  have hmono (a b d : ℝ) (hb : 0 ≤ b) (hcap : b ≤ 6*N)
      (he : 0 ≤ beta*b+d) (ha : 0 ≤ a+beta*b+d) :
      X^a*Y^b*m^d ≤ (1+K)^(6*N) := by
    have H := monomial_le_common (a := a) (b := b) (d := d) (A := 0) (B := 0) (D := 0) (L := 6*N)
      hX hX1 hY hm hmX hK hcurve hb
      (by simpa only [sub_zero] using he)
      (by simpa only [sub_zero, add_assoc] using ha)
      (by simpa only [sub_zero] using hcap)
    simpa only [Real.rpow_zero, mul_one, one_mul] using H
  have e0 : X ^ (((-7 / 2 : ℝ) + (2 + q) + (2 + q) + (2 + q)) : ℝ) * Y ^ ((0 + 0 + 0 + 0) : ℝ) * m ^ ((0 + 0 + 0 + 0) : ℝ) ≤ (1+K)^(6*N) := by
    apply hmono
    · linarith only [hN]
    · linarith only [hN]
    · nlinarith only [hbeta.le, hbhalf, hNB, hq]
    · nlinarith only [hbeta.le, hbhalf, hNB, hq]
  have e1 : X ^ (((-7 / 2 : ℝ) + (2 + q) + (2 + q) + 0) : ℝ) * Y ^ ((0 + 0 + 0 + ((-1) + (2 * N))) : ℝ) * m ^ ((0 + 0 + 0 + 0) : ℝ) ≤ (1+K)^(6*N) := by
    apply hmono
    · linarith only [hN]
    · linarith only [hN]
    · nlinarith only [hbeta.le, hbhalf, hNB, hq]
    · nlinarith only [hbeta.le, hbhalf, hNB, hq]
  have e2 : X ^ (((-7 / 2 : ℝ) + (2 + q) + 0 + (2 + q)) : ℝ) * Y ^ ((0 + 0 + ((-1) + (2 * N)) + 0) : ℝ) * m ^ ((0 + 0 + 0 + 0) : ℝ) ≤ (1+K)^(6*N) := by
    apply hmono
    · linarith only [hN]
    · linarith only [hN]
    · nlinarith only [hbeta.le, hbhalf, hNB, hq]
    · nlinarith only [hbeta.le, hbhalf, hNB, hq]
  have e3 : X ^ (((-7 / 2 : ℝ) + (2 + q) + 0 + 0) : ℝ) * Y ^ ((0 + 0 + ((-1) + (2 * N)) + ((-1) + (2 * N))) : ℝ) * m ^ ((0 + 0 + 0 + 0) : ℝ) ≤ (1+K)^(6*N) := by
    apply hmono
    · linarith only [hN]
    · linarith only [hN]
    · nlinarith only [hbeta.le, hbhalf, hNB, hq]
    · nlinarith only [hbeta.le, hbhalf, hNB, hq]
  have e4 : X ^ (((-7 / 2 : ℝ) + 0 + (2 + q) + (2 + q)) : ℝ) * Y ^ ((0 + ((-1) + (2 * N)) + 0 + 0) : ℝ) * m ^ ((0 + 0 + 0 + 0) : ℝ) ≤ (1+K)^(6*N) := by
    apply hmono
    · linarith only [hN]
    · linarith only [hN]
    · nlinarith only [hbeta.le, hbhalf, hNB, hq]
    · nlinarith only [hbeta.le, hbhalf, hNB, hq]
  have e5 : X ^ (((-7 / 2 : ℝ) + 0 + (2 + q) + 0) : ℝ) * Y ^ ((0 + ((-1) + (2 * N)) + 0 + ((-1) + (2 * N))) : ℝ) * m ^ ((0 + 0 + 0 + 0) : ℝ) ≤ (1+K)^(6*N) := by
    apply hmono
    · linarith only [hN]
    · linarith only [hN]
    · nlinarith only [hbeta.le, hbhalf, hNB, hq]
    · nlinarith only [hbeta.le, hbhalf, hNB, hq]
  have e6 : X ^ (((-7 / 2 : ℝ) + 0 + 0 + (2 + q)) : ℝ) * Y ^ ((0 + ((-1) + (2 * N)) + ((-1) + (2 * N)) + 0) : ℝ) * m ^ ((0 + 0 + 0 + 0) : ℝ) ≤ (1+K)^(6*N) := by
    apply hmono
    · linarith only [hN]
    · linarith only [hN]
    · nlinarith only [hbeta.le, hbhalf, hNB, hq]
    · nlinarith only [hbeta.le, hbhalf, hNB, hq]
  have e7 : X ^ (((-7 / 2 : ℝ) + 0 + 0 + 0) : ℝ) * Y ^ ((0 + ((-1) + (2 * N)) + ((-1) + (2 * N)) + ((-1) + (2 * N))) : ℝ) * m ^ ((0 + 0 + 0 + 0) : ℝ) ≤ (1+K)^(6*N) := by
    apply hmono
    · linarith only [hN]
    · linarith only [hN]
    · nlinarith only [hbeta.le, hbhalf, hNB, hq]
    · nlinarith only [hbeta.le, hbhalf, hNB, hq]
  have e8 : X ^ (((-5 / 2 : ℝ) + (2 + q) + (3 + (2 * q))) : ℝ) * Y ^ ((0 + 0 + 0) : ℝ) * m ^ ((0 + 0 + 0) : ℝ) ≤ (1+K)^(6*N) := by
    apply hmono
    · linarith only [hN]
    · linarith only [hN]
    · nlinarith only [hbeta.le, hbhalf, hNB, hq]
    · nlinarith only [hbeta.le, hbhalf, hNB, hq]
  have e9 : X ^ (((-5 / 2 : ℝ) + (2 + q) + (2 + q)) : ℝ) * Y ^ ((0 + 0 + ((-1) + N)) : ℝ) * m ^ ((0 + 0 + (-1 / 2 : ℝ)) : ℝ) ≤ (1+K)^(6*N) := by
    apply hmono
    · linarith only [hN]
    · linarith only [hN]
    · nlinarith only [hbeta.le, hbhalf, hNB, hq]
    · nlinarith only [hbeta.le, hbhalf, hNB, hq]
  have e10 : X ^ (((-5 / 2 : ℝ) + (2 + q) + 0) : ℝ) * Y ^ ((0 + 0 + ((-2) + (2 * N))) : ℝ) * m ^ ((0 + 0 + 0) : ℝ) ≤ (1+K)^(6*N) := by
    apply hmono
    · linarith only [hN]
    · linarith only [hN]
    · nlinarith only [hbeta.le, hbhalf, hNB, hq]
    · nlinarith only [hbeta.le, hbhalf, hNB, hq]
  have e11 : X ^ (((-5 / 2 : ℝ) + 0 + (3 + (2 * q))) : ℝ) * Y ^ ((0 + ((-1) + (2 * N)) + 0) : ℝ) * m ^ ((0 + 0 + 0) : ℝ) ≤ (1+K)^(6*N) := by
    apply hmono
    · linarith only [hN]
    · linarith only [hN]
    · nlinarith only [hbeta.le, hbhalf, hNB, hq]
    · nlinarith only [hbeta.le, hbhalf, hNB, hq]
  have e12 : X ^ (((-5 / 2 : ℝ) + 0 + (2 + q)) : ℝ) * Y ^ ((0 + ((-1) + (2 * N)) + ((-1) + N)) : ℝ) * m ^ ((0 + 0 + (-1 / 2 : ℝ)) : ℝ) ≤ (1+K)^(6*N) := by
    apply hmono
    · linarith only [hN]
    · linarith only [hN]
    · nlinarith only [hbeta.le, hbhalf, hNB, hq]
    · nlinarith only [hbeta.le, hbhalf, hNB, hq]
  have e13 : X ^ (((-5 / 2 : ℝ) + 0 + 0) : ℝ) * Y ^ ((0 + ((-1) + (2 * N)) + ((-2) + (2 * N))) : ℝ) * m ^ ((0 + 0 + 0) : ℝ) ≤ (1+K)^(6*N) := by
    apply hmono
    · linarith only [hN]
    · linarith only [hN]
    · nlinarith only [hbeta.le, hbhalf, hNB, hq]
    · nlinarith only [hbeta.le, hbhalf, hNB, hq]
  have e14 : X ^ (((-3 / 2 : ℝ) + (2 + q) + (2 + q) + q) : ℝ) * Y ^ ((0 + 0 + 0 + 0) : ℝ) * m ^ ((0 + 0 + 0 + 0) : ℝ) ≤ (1+K)^(6*N) := by
    apply hmono
    · linarith only [hN]
    · linarith only [hN]
    · nlinarith only [hbeta.le, hbhalf, hNB, hq]
    · nlinarith only [hbeta.le, hbhalf, hNB, hq]
  have e15 : X ^ (((-3 / 2 : ℝ) + (2 + q) + (2 + q) + (-3 / 2 : ℝ)) : ℝ) * Y ^ ((0 + 0 + 0 + ((-1) + N)) : ℝ) * m ^ ((0 + 0 + 0 + 0) : ℝ) ≤ (1+K)^(6*N) := by
    apply hmono
    · linarith only [hN]
    · linarith only [hN]
    · nlinarith only [hbeta.le, hbhalf, hNB, hq]
    · nlinarith only [hbeta.le, hbhalf, hNB, hq]
  have e16 : X ^ (((-3 / 2 : ℝ) + (2 + q) + 0 + q) : ℝ) * Y ^ ((0 + 0 + ((-1) + (2 * N)) + 0) : ℝ) * m ^ ((0 + 0 + 0 + 0) : ℝ) ≤ (1+K)^(6*N) := by
    apply hmono
    · linarith only [hN]
    · linarith only [hN]
    · nlinarith only [hbeta.le, hbhalf, hNB, hq]
    · nlinarith only [hbeta.le, hbhalf, hNB, hq]
  have e17 : X ^ (((-3 / 2 : ℝ) + (2 + q) + 0 + (-3 / 2 : ℝ)) : ℝ) * Y ^ ((0 + 0 + ((-1) + (2 * N)) + ((-1) + N)) : ℝ) * m ^ ((0 + 0 + 0 + 0) : ℝ) ≤ (1+K)^(6*N) := by
    apply hmono
    · linarith only [hN]
    · linarith only [hN]
    · nlinarith only [hbeta.le, hbhalf, hNB, hq]
    · nlinarith only [hbeta.le, hbhalf, hNB, hq]
  have e18 : X ^ (((-3 / 2 : ℝ) + 0 + (2 + q) + q) : ℝ) * Y ^ ((0 + ((-1) + (2 * N)) + 0 + 0) : ℝ) * m ^ ((0 + 0 + 0 + 0) : ℝ) ≤ (1+K)^(6*N) := by
    apply hmono
    · linarith only [hN]
    · linarith only [hN]
    · nlinarith only [hbeta.le, hbhalf, hNB, hq]
    · nlinarith only [hbeta.le, hbhalf, hNB, hq]
  have e19 : X ^ (((-3 / 2 : ℝ) + 0 + (2 + q) + (-3 / 2 : ℝ)) : ℝ) * Y ^ ((0 + ((-1) + (2 * N)) + 0 + ((-1) + N)) : ℝ) * m ^ ((0 + 0 + 0 + 0) : ℝ) ≤ (1+K)^(6*N) := by
    apply hmono
    · linarith only [hN]
    · linarith only [hN]
    · nlinarith only [hbeta.le, hbhalf, hNB, hq]
    · nlinarith only [hbeta.le, hbhalf, hNB, hq]
  have e20 : X ^ (((-3 / 2 : ℝ) + 0 + 0 + q) : ℝ) * Y ^ ((0 + ((-1) + (2 * N)) + ((-1) + (2 * N)) + 0) : ℝ) * m ^ ((0 + 0 + 0 + 0) : ℝ) ≤ (1+K)^(6*N) := by
    apply hmono
    · linarith only [hN]
    · linarith only [hN]
    · nlinarith only [hbeta.le, hbhalf, hNB, hq]
    · nlinarith only [hbeta.le, hbhalf, hNB, hq]
  have e21 : X ^ (((-3 / 2 : ℝ) + 0 + 0 + (-3 / 2 : ℝ)) : ℝ) * Y ^ ((0 + ((-1) + (2 * N)) + ((-1) + (2 * N)) + ((-1) + N)) : ℝ) * m ^ ((0 + 0 + 0 + 0) : ℝ) ≤ (1+K)^(6*N) := by
    apply hmono
    · linarith only [hN]
    · linarith only [hN]
    · nlinarith only [hbeta.le, hbhalf, hNB, hq]
    · nlinarith only [hbeta.le, hbhalf, hNB, hq]
  have e22 : X ^ (((-3 / 2 : ℝ) + (4 + (3 * q))) : ℝ) * Y ^ ((0 + 0) : ℝ) * m ^ ((0 + 0) : ℝ) ≤ (1+K)^(6*N) := by
    apply hmono
    · linarith only [hN]
    · linarith only [hN]
    · nlinarith only [hbeta.le, hbhalf, hNB, hq]
    · nlinarith only [hbeta.le, hbhalf, hNB, hq]
  have e23 : X ^ (((-3 / 2 : ℝ) + (2 + q)) : ℝ) * Y ^ ((0 + ((-2) + N)) : ℝ) * m ^ ((0 + (-1 / 2 : ℝ)) : ℝ) ≤ (1+K)^(6*N) := by
    apply hmono
    · linarith only [hN]
    · linarith only [hN]
    · nlinarith only [hbeta.le, hbhalf, hNB, hq]
    · nlinarith only [hbeta.le, hbhalf, hNB, hq]
  have e24 : X ^ (((-3 / 2 : ℝ) + 0) : ℝ) * Y ^ ((0 + ((-3) + (2 * N))) : ℝ) * m ^ ((0 + 0) : ℝ) ≤ (1+K)^(6*N) := by
    apply hmono
    · linarith only [hN]
    · linarith only [hN]
    · nlinarith only [hbeta.le, hbhalf, hNB, hq]
    · nlinarith only [hbeta.le, hbhalf, hNB, hq]
  have e25 : X ^ (((-1 / 2 : ℝ) + (3 + (2 * q)) + q) : ℝ) * Y ^ ((0 + 0 + 0) : ℝ) * m ^ ((0 + 0 + 0) : ℝ) ≤ (1+K)^(6*N) := by
    apply hmono
    · linarith only [hN]
    · linarith only [hN]
    · nlinarith only [hbeta.le, hbhalf, hNB, hq]
    · nlinarith only [hbeta.le, hbhalf, hNB, hq]
  have e26 : X ^ (((-1 / 2 : ℝ) + (3 + (2 * q)) + (-3 / 2 : ℝ)) : ℝ) * Y ^ ((0 + 0 + ((-1) + N)) : ℝ) * m ^ ((0 + 0 + 0) : ℝ) ≤ (1+K)^(6*N) := by
    apply hmono
    · linarith only [hN]
    · linarith only [hN]
    · nlinarith only [hbeta.le, hbhalf, hNB, hq]
    · nlinarith only [hbeta.le, hbhalf, hNB, hq]
  have e27 : X ^ (((-1 / 2 : ℝ) + (2 + q) + q) : ℝ) * Y ^ ((0 + ((-1) + N) + 0) : ℝ) * m ^ ((0 + (-1 / 2 : ℝ) + 0) : ℝ) ≤ (1+K)^(6*N) := by
    apply hmono
    · linarith only [hN]
    · linarith only [hN]
    · nlinarith only [hbeta.le, hbhalf, hNB, hq]
    · nlinarith only [hbeta.le, hbhalf, hNB, hq]
  have e28 : X ^ (((-1 / 2 : ℝ) + (2 + q) + (-3 / 2 : ℝ)) : ℝ) * Y ^ ((0 + ((-1) + N) + ((-1) + N)) : ℝ) * m ^ ((0 + (-1 / 2 : ℝ) + 0) : ℝ) ≤ (1+K)^(6*N) := by
    apply hmono
    · linarith only [hN]
    · linarith only [hN]
    · nlinarith only [hbeta.le, hbhalf, hNB, hq]
    · nlinarith only [hbeta.le, hbhalf, hNB, hq]
  have e29 : X ^ (((-1 / 2 : ℝ) + 0 + q) : ℝ) * Y ^ ((0 + ((-2) + (2 * N)) + 0) : ℝ) * m ^ ((0 + 0 + 0) : ℝ) ≤ (1+K)^(6*N) := by
    apply hmono
    · linarith only [hN]
    · linarith only [hN]
    · nlinarith only [hbeta.le, hbhalf, hNB, hq]
    · nlinarith only [hbeta.le, hbhalf, hNB, hq]
  have e30 : X ^ (((-1 / 2 : ℝ) + 0 + (-3 / 2 : ℝ)) : ℝ) * Y ^ ((0 + ((-2) + (2 * N)) + ((-1) + N)) : ℝ) * m ^ ((0 + 0 + 0) : ℝ) ≤ (1+K)^(6*N) := by
    apply hmono
    · linarith only [hN]
    · linarith only [hN]
    · nlinarith only [hbeta.le, hbhalf, hNB, hq]
    · nlinarith only [hbeta.le, hbhalf, hNB, hq]
  have e31 : X ^ (((-1 / 2 : ℝ) + (2 + q) + (1 + (2 * q))) : ℝ) * Y ^ ((0 + 0 + 0) : ℝ) * m ^ ((0 + 0 + 0) : ℝ) ≤ (1+K)^(6*N) := by
    apply hmono
    · linarith only [hN]
    · linarith only [hN]
    · nlinarith only [hbeta.le, hbhalf, hNB, hq]
    · nlinarith only [hbeta.le, hbhalf, hNB, hq]
  have e32 : X ^ (((-1 / 2 : ℝ) + (2 + q) + (-3 / 2 : ℝ)) : ℝ) * Y ^ ((0 + 0 + ((-2) + N)) : ℝ) * m ^ ((0 + 0 + 0) : ℝ) ≤ (1+K)^(6*N) := by
    apply hmono
    · linarith only [hN]
    · linarith only [hN]
    · nlinarith only [hbeta.le, hbhalf, hNB, hq]
    · nlinarith only [hbeta.le, hbhalf, hNB, hq]
  have e33 : X ^ (((-1 / 2 : ℝ) + 0 + (1 + (2 * q))) : ℝ) * Y ^ ((0 + ((-1) + (2 * N)) + 0) : ℝ) * m ^ ((0 + 0 + 0) : ℝ) ≤ (1+K)^(6*N) := by
    apply hmono
    · linarith only [hN]
    · linarith only [hN]
    · nlinarith only [hbeta.le, hbhalf, hNB, hq]
    · nlinarith only [hbeta.le, hbhalf, hNB, hq]
  have e34 : X ^ (((-1 / 2 : ℝ) + 0 + (-3 / 2 : ℝ)) : ℝ) * Y ^ ((0 + ((-1) + (2 * N)) + ((-2) + N)) : ℝ) * m ^ ((0 + 0 + 0) : ℝ) ≤ (1+K)^(6*N) := by
    apply hmono
    · linarith only [hN]
    · linarith only [hN]
    · nlinarith only [hbeta.le, hbhalf, hNB, hq]
    · nlinarith only [hbeta.le, hbhalf, hNB, hq]
  calc
    _ = 1 * (X ^ (((-7 / 2 : ℝ) + (2 + q) + (2 + q) + (2 + q)) : ℝ) * Y ^ ((0 + 0 + 0 + 0) : ℝ) * m ^ ((0 + 0 + 0 + 0) : ℝ)) +
        1 * (X ^ (((-7 / 2 : ℝ) + (2 + q) + (2 + q) + 0) : ℝ) * Y ^ ((0 + 0 + 0 + ((-1) + (2 * N))) : ℝ) * m ^ ((0 + 0 + 0 + 0) : ℝ)) +
        1 * (X ^ (((-7 / 2 : ℝ) + (2 + q) + 0 + (2 + q)) : ℝ) * Y ^ ((0 + 0 + ((-1) + (2 * N)) + 0) : ℝ) * m ^ ((0 + 0 + 0 + 0) : ℝ)) +
        1 * (X ^ (((-7 / 2 : ℝ) + (2 + q) + 0 + 0) : ℝ) * Y ^ ((0 + 0 + ((-1) + (2 * N)) + ((-1) + (2 * N))) : ℝ) * m ^ ((0 + 0 + 0 + 0) : ℝ)) +
        1 * (X ^ (((-7 / 2 : ℝ) + 0 + (2 + q) + (2 + q)) : ℝ) * Y ^ ((0 + ((-1) + (2 * N)) + 0 + 0) : ℝ) * m ^ ((0 + 0 + 0 + 0) : ℝ)) +
        1 * (X ^ (((-7 / 2 : ℝ) + 0 + (2 + q) + 0) : ℝ) * Y ^ ((0 + ((-1) + (2 * N)) + 0 + ((-1) + (2 * N))) : ℝ) * m ^ ((0 + 0 + 0 + 0) : ℝ)) +
        1 * (X ^ (((-7 / 2 : ℝ) + 0 + 0 + (2 + q)) : ℝ) * Y ^ ((0 + ((-1) + (2 * N)) + ((-1) + (2 * N)) + 0) : ℝ) * m ^ ((0 + 0 + 0 + 0) : ℝ)) +
        1 * (X ^ (((-7 / 2 : ℝ) + 0 + 0 + 0) : ℝ) * Y ^ ((0 + ((-1) + (2 * N)) + ((-1) + (2 * N)) + ((-1) + (2 * N))) : ℝ) * m ^ ((0 + 0 + 0 + 0) : ℝ)) +
        3 * (X ^ (((-5 / 2 : ℝ) + (2 + q) + (3 + (2 * q))) : ℝ) * Y ^ ((0 + 0 + 0) : ℝ) * m ^ ((0 + 0 + 0) : ℝ)) +
        3 * (X ^ (((-5 / 2 : ℝ) + (2 + q) + (2 + q)) : ℝ) * Y ^ ((0 + 0 + ((-1) + N)) : ℝ) * m ^ ((0 + 0 + (-1 / 2 : ℝ)) : ℝ)) +
        3 * (X ^ (((-5 / 2 : ℝ) + (2 + q) + 0) : ℝ) * Y ^ ((0 + 0 + ((-2) + (2 * N))) : ℝ) * m ^ ((0 + 0 + 0) : ℝ)) +
        3 * (X ^ (((-5 / 2 : ℝ) + 0 + (3 + (2 * q))) : ℝ) * Y ^ ((0 + ((-1) + (2 * N)) + 0) : ℝ) * m ^ ((0 + 0 + 0) : ℝ)) +
        3 * (X ^ (((-5 / 2 : ℝ) + 0 + (2 + q)) : ℝ) * Y ^ ((0 + ((-1) + (2 * N)) + ((-1) + N)) : ℝ) * m ^ ((0 + 0 + (-1 / 2 : ℝ)) : ℝ)) +
        3 * (X ^ (((-5 / 2 : ℝ) + 0 + 0) : ℝ) * Y ^ ((0 + ((-1) + (2 * N)) + ((-2) + (2 * N))) : ℝ) * m ^ ((0 + 0 + 0) : ℝ)) +
        1 * (X ^ (((-3 / 2 : ℝ) + (2 + q) + (2 + q) + q) : ℝ) * Y ^ ((0 + 0 + 0 + 0) : ℝ) * m ^ ((0 + 0 + 0 + 0) : ℝ)) +
        1 * (X ^ (((-3 / 2 : ℝ) + (2 + q) + (2 + q) + (-3 / 2 : ℝ)) : ℝ) * Y ^ ((0 + 0 + 0 + ((-1) + N)) : ℝ) * m ^ ((0 + 0 + 0 + 0) : ℝ)) +
        1 * (X ^ (((-3 / 2 : ℝ) + (2 + q) + 0 + q) : ℝ) * Y ^ ((0 + 0 + ((-1) + (2 * N)) + 0) : ℝ) * m ^ ((0 + 0 + 0 + 0) : ℝ)) +
        1 * (X ^ (((-3 / 2 : ℝ) + (2 + q) + 0 + (-3 / 2 : ℝ)) : ℝ) * Y ^ ((0 + 0 + ((-1) + (2 * N)) + ((-1) + N)) : ℝ) * m ^ ((0 + 0 + 0 + 0) : ℝ)) +
        1 * (X ^ (((-3 / 2 : ℝ) + 0 + (2 + q) + q) : ℝ) * Y ^ ((0 + ((-1) + (2 * N)) + 0 + 0) : ℝ) * m ^ ((0 + 0 + 0 + 0) : ℝ)) +
        1 * (X ^ (((-3 / 2 : ℝ) + 0 + (2 + q) + (-3 / 2 : ℝ)) : ℝ) * Y ^ ((0 + ((-1) + (2 * N)) + 0 + ((-1) + N)) : ℝ) * m ^ ((0 + 0 + 0 + 0) : ℝ)) +
        1 * (X ^ (((-3 / 2 : ℝ) + 0 + 0 + q) : ℝ) * Y ^ ((0 + ((-1) + (2 * N)) + ((-1) + (2 * N)) + 0) : ℝ) * m ^ ((0 + 0 + 0 + 0) : ℝ)) +
        1 * (X ^ (((-3 / 2 : ℝ) + 0 + 0 + (-3 / 2 : ℝ)) : ℝ) * Y ^ ((0 + ((-1) + (2 * N)) + ((-1) + (2 * N)) + ((-1) + N)) : ℝ) * m ^ ((0 + 0 + 0 + 0) : ℝ)) +
        1 * (X ^ (((-3 / 2 : ℝ) + (4 + (3 * q))) : ℝ) * Y ^ ((0 + 0) : ℝ) * m ^ ((0 + 0) : ℝ)) +
        1 * (X ^ (((-3 / 2 : ℝ) + (2 + q)) : ℝ) * Y ^ ((0 + ((-2) + N)) : ℝ) * m ^ ((0 + (-1 / 2 : ℝ)) : ℝ)) +
        1 * (X ^ (((-3 / 2 : ℝ) + 0) : ℝ) * Y ^ ((0 + ((-3) + (2 * N))) : ℝ) * m ^ ((0 + 0) : ℝ)) +
        2 * (X ^ (((-1 / 2 : ℝ) + (3 + (2 * q)) + q) : ℝ) * Y ^ ((0 + 0 + 0) : ℝ) * m ^ ((0 + 0 + 0) : ℝ)) +
        2 * (X ^ (((-1 / 2 : ℝ) + (3 + (2 * q)) + (-3 / 2 : ℝ)) : ℝ) * Y ^ ((0 + 0 + ((-1) + N)) : ℝ) * m ^ ((0 + 0 + 0) : ℝ)) +
        2 * (X ^ (((-1 / 2 : ℝ) + (2 + q) + q) : ℝ) * Y ^ ((0 + ((-1) + N) + 0) : ℝ) * m ^ ((0 + (-1 / 2 : ℝ) + 0) : ℝ)) +
        2 * (X ^ (((-1 / 2 : ℝ) + (2 + q) + (-3 / 2 : ℝ)) : ℝ) * Y ^ ((0 + ((-1) + N) + ((-1) + N)) : ℝ) * m ^ ((0 + (-1 / 2 : ℝ) + 0) : ℝ)) +
        2 * (X ^ (((-1 / 2 : ℝ) + 0 + q) : ℝ) * Y ^ ((0 + ((-2) + (2 * N)) + 0) : ℝ) * m ^ ((0 + 0 + 0) : ℝ)) +
        2 * (X ^ (((-1 / 2 : ℝ) + 0 + (-3 / 2 : ℝ)) : ℝ) * Y ^ ((0 + ((-2) + (2 * N)) + ((-1) + N)) : ℝ) * m ^ ((0 + 0 + 0) : ℝ)) +
        1 * (X ^ (((-1 / 2 : ℝ) + (2 + q) + (1 + (2 * q))) : ℝ) * Y ^ ((0 + 0 + 0) : ℝ) * m ^ ((0 + 0 + 0) : ℝ)) +
        1 * (X ^ (((-1 / 2 : ℝ) + (2 + q) + (-3 / 2 : ℝ)) : ℝ) * Y ^ ((0 + 0 + ((-2) + N)) : ℝ) * m ^ ((0 + 0 + 0) : ℝ)) +
        1 * (X ^ (((-1 / 2 : ℝ) + 0 + (1 + (2 * q))) : ℝ) * Y ^ ((0 + ((-1) + (2 * N)) + 0) : ℝ) * m ^ ((0 + 0 + 0) : ℝ)) +
        1 * (X ^ (((-1 / 2 : ℝ) + 0 + (-3 / 2 : ℝ)) : ℝ) * Y ^ ((0 + ((-1) + (2 * N)) + ((-2) + N)) : ℝ) * m ^ ((0 + 0 + 0) : ℝ)) := by
      simp only [sub_eq_add_neg, Real.rpow_add hX, Real.rpow_add hY, Real.rpow_add hm,
        Real.rpow_zero, Real.rpow_one, one_mul, mul_one]
      ring
    _ ≤ 1*((1+K)^(6*N)) + 1*((1+K)^(6*N)) + 1*((1+K)^(6*N)) + 1*((1+K)^(6*N)) + 1*((1+K)^(6*N)) + 1*((1+K)^(6*N)) + 1*((1+K)^(6*N)) + 1*((1+K)^(6*N)) + 3*((1+K)^(6*N)) + 3*((1+K)^(6*N)) + 3*((1+K)^(6*N)) + 3*((1+K)^(6*N)) + 3*((1+K)^(6*N)) + 3*((1+K)^(6*N)) + 1*((1+K)^(6*N)) + 1*((1+K)^(6*N)) + 1*((1+K)^(6*N)) + 1*((1+K)^(6*N)) + 1*((1+K)^(6*N)) + 1*((1+K)^(6*N)) + 1*((1+K)^(6*N)) + 1*((1+K)^(6*N)) + 1*((1+K)^(6*N)) + 1*((1+K)^(6*N)) + 1*((1+K)^(6*N)) + 2*((1+K)^(6*N)) + 2*((1+K)^(6*N)) + 2*((1+K)^(6*N)) + 2*((1+K)^(6*N)) + 2*((1+K)^(6*N)) + 2*((1+K)^(6*N)) + 1*((1+K)^(6*N)) + 1*((1+K)^(6*N)) + 1*((1+K)^(6*N)) + 1*((1+K)^(6*N)) := by
      exact (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left e0 (by norm_num : (0:ℝ) ≤ 1)) (mul_le_mul_of_nonneg_left e1 (by norm_num : (0:ℝ) ≤ 1))) (mul_le_mul_of_nonneg_left e2 (by norm_num : (0:ℝ) ≤ 1))) (mul_le_mul_of_nonneg_left e3 (by norm_num : (0:ℝ) ≤ 1))) (mul_le_mul_of_nonneg_left e4 (by norm_num : (0:ℝ) ≤ 1))) (mul_le_mul_of_nonneg_left e5 (by norm_num : (0:ℝ) ≤ 1))) (mul_le_mul_of_nonneg_left e6 (by norm_num : (0:ℝ) ≤ 1))) (mul_le_mul_of_nonneg_left e7 (by norm_num : (0:ℝ) ≤ 1))) (mul_le_mul_of_nonneg_left e8 (by norm_num : (0:ℝ) ≤ 3))) (mul_le_mul_of_nonneg_left e9 (by norm_num : (0:ℝ) ≤ 3))) (mul_le_mul_of_nonneg_left e10 (by norm_num : (0:ℝ) ≤ 3))) (mul_le_mul_of_nonneg_left e11 (by norm_num : (0:ℝ) ≤ 3))) (mul_le_mul_of_nonneg_left e12 (by norm_num : (0:ℝ) ≤ 3))) (mul_le_mul_of_nonneg_left e13 (by norm_num : (0:ℝ) ≤ 3))) (mul_le_mul_of_nonneg_left e14 (by norm_num : (0:ℝ) ≤ 1))) (mul_le_mul_of_nonneg_left e15 (by norm_num : (0:ℝ) ≤ 1))) (mul_le_mul_of_nonneg_left e16 (by norm_num : (0:ℝ) ≤ 1))) (mul_le_mul_of_nonneg_left e17 (by norm_num : (0:ℝ) ≤ 1))) (mul_le_mul_of_nonneg_left e18 (by norm_num : (0:ℝ) ≤ 1))) (mul_le_mul_of_nonneg_left e19 (by norm_num : (0:ℝ) ≤ 1))) (mul_le_mul_of_nonneg_left e20 (by norm_num : (0:ℝ) ≤ 1))) (mul_le_mul_of_nonneg_left e21 (by norm_num : (0:ℝ) ≤ 1))) (mul_le_mul_of_nonneg_left e22 (by norm_num : (0:ℝ) ≤ 1))) (mul_le_mul_of_nonneg_left e23 (by norm_num : (0:ℝ) ≤ 1))) (mul_le_mul_of_nonneg_left e24 (by norm_num : (0:ℝ) ≤ 1))) (mul_le_mul_of_nonneg_left e25 (by norm_num : (0:ℝ) ≤ 2))) (mul_le_mul_of_nonneg_left e26 (by norm_num : (0:ℝ) ≤ 2))) (mul_le_mul_of_nonneg_left e27 (by norm_num : (0:ℝ) ≤ 2))) (mul_le_mul_of_nonneg_left e28 (by norm_num : (0:ℝ) ≤ 2))) (mul_le_mul_of_nonneg_left e29 (by norm_num : (0:ℝ) ≤ 2))) (mul_le_mul_of_nonneg_left e30 (by norm_num : (0:ℝ) ≤ 2))) (mul_le_mul_of_nonneg_left e31 (by norm_num : (0:ℝ) ≤ 1))) (mul_le_mul_of_nonneg_left e32 (by norm_num : (0:ℝ) ≤ 1))) (mul_le_mul_of_nonneg_left e33 (by norm_num : (0:ℝ) ≤ 1))) (mul_le_mul_of_nonneg_left e34 (by norm_num : (0:ℝ) ≤ 1)))
    _ = _ := by ring

end CriticalCollapse.RiiOwnerC
