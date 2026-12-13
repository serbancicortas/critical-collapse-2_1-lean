module

public import CriticalCollapse.Proofs.RiiOwnerC.FourthWeightsA
public import CriticalCollapse.Proofs.RiiOwnerC.FourthWeightsB
public import CriticalCollapse.Proofs.RiiOwnerC.FourthWeightsC

@[expose] public section

namespace CriticalCollapse.RiiOwnerC

/-- Graph node #dV4-r (arXiv v1 L.1876), complete source weight polynomial:
all seven groups have the three stated powers, with one uniform coefficient. -/
theorem radiusFourth_weight_product (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    
    (X^(3*q+3)+Y^(N-2)*m^(-1/2:ℝ)+Y^(N-3)*X^(-1/2:ℝ)) * (X^(q+2)+Y^(2*N-1)) +
      2 * (X^(2*q+2)+Y^(N-2)*m^(-1/2:ℝ)) *
        (X^(2*q+3)+X^(q+2)*Y^(N-1)*m^(-1/2:ℝ)+Y^(2*N-2)) +
      (X^(q+1)+Y^(N-1)*m^(-1/2:ℝ)) *
        (X^(3*q+4)+X^(q+2)*Y^(N-2)*m^(-1/2:ℝ)+Y^(2*N-3)) +
      (X^(2*q+3)+X^(q+2)*Y^(N-1)*m^(-1/2:ℝ)+Y^(2*N-2)) *
        (X^(q+1)+X^(-1/2:ℝ)*Y^(N-1))^2 +
      4 * (X^(q+2)+Y^(2*N-1)) * (X^(q+1)+X^(-1/2:ℝ)*Y^(N-1)) *
        (X^(2*q+2)+X^(-1/2:ℝ)*Y^(N-2)) +
      2 * X * (X^(2*q+2)+X^(-1/2:ℝ)*Y^(N-2))^2 +
      2 * X * (X^(q+1)+X^(-1/2:ℝ)*Y^(N-1)) *
        (X^(3*q+3)+X^(-1/2:ℝ)*Y^(N-3)+X^(q+1)*Y^(N-2)*m^(-1/2:ℝ)) ≤
      88 * (1+K) ^ (4*N) * (X ^ (4*q+5) + X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) + Y ^ (N-3)) := by
  intro q
  let W := (1+K) ^ (4*N) * (X ^ (4*q+5) + X ^ (q+2) * Y ^ (N-2) * m ^ (-1/2 : ℝ) + Y ^ (N-3))
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15⟩ := radiusFourth_weight_termsA N hN hX hX1 hY hm hmX hK hcurve
  obtain ⟨e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, e30, e31⟩ := radiusFourth_weight_termsB N hN hX hX1 hY hm hmX hK hcurve
  obtain ⟨e32, e33, e34, e35, e36, e37, e38, e39, e40, e41, e42, e43, e44, e45, e46, e47⟩ := radiusFourth_weight_termsC N hN hX hX1 hY hm hmX hK hcurve
  calc
    _ = (X ^ ((3 + (3 * q)) + (2 + q) : ℝ) * Y ^ (0 + 0 : ℝ) * m ^ (0 + 0 : ℝ)) +
        (X ^ ((3 + (3 * q)) + 0 : ℝ) * Y ^ (0 + ((-1) + (2 * N)) : ℝ) * m ^ (0 + 0 : ℝ)) +
        (X ^ (0 + (2 + q) : ℝ) * Y ^ (((-2) + N) + 0 : ℝ) * m ^ ((-1 / 2 : ℝ) + 0 : ℝ)) +
        (X ^ (0 + 0 : ℝ) * Y ^ (((-2) + N) + ((-1) + (2 * N)) : ℝ) * m ^ ((-1 / 2 : ℝ) + 0 : ℝ)) +
        (X ^ ((-1 / 2 : ℝ) + (2 + q) : ℝ) * Y ^ (((-3) + N) + 0 : ℝ) * m ^ (0 + 0 : ℝ)) +
        (X ^ ((-1 / 2 : ℝ) + 0 : ℝ) * Y ^ (((-3) + N) + ((-1) + (2 * N)) : ℝ) * m ^ (0 + 0 : ℝ)) +
        2 * (X ^ ((2 + (2 * q)) + (3 + (2 * q)) : ℝ) * Y ^ (0 + 0 : ℝ) * m ^ (0 + 0 : ℝ)) +
        2 * (X ^ ((2 + (2 * q)) + (2 + q) : ℝ) * Y ^ (0 + ((-1) + N) : ℝ) * m ^ (0 + (-1 / 2 : ℝ) : ℝ)) +
        2 * (X ^ ((2 + (2 * q)) + 0 : ℝ) * Y ^ (0 + ((-2) + (2 * N)) : ℝ) * m ^ (0 + 0 : ℝ)) +
        2 * (X ^ (0 + (3 + (2 * q)) : ℝ) * Y ^ (((-2) + N) + 0 : ℝ) * m ^ ((-1 / 2 : ℝ) + 0 : ℝ)) +
        2 * (X ^ (0 + (2 + q) : ℝ) * Y ^ (((-2) + N) + ((-1) + N) : ℝ) * m ^ ((-1 / 2 : ℝ) + (-1 / 2 : ℝ) : ℝ)) +
        2 * (X ^ (0 + 0 : ℝ) * Y ^ (((-2) + N) + ((-2) + (2 * N)) : ℝ) * m ^ ((-1 / 2 : ℝ) + 0 : ℝ)) +
        (X ^ ((1 + q) + (4 + (3 * q)) : ℝ) * Y ^ (0 + 0 : ℝ) * m ^ (0 + 0 : ℝ)) +
        (X ^ ((1 + q) + (2 + q) : ℝ) * Y ^ (0 + ((-2) + N) : ℝ) * m ^ (0 + (-1 / 2 : ℝ) : ℝ)) +
        (X ^ ((1 + q) + 0 : ℝ) * Y ^ (0 + ((-3) + (2 * N)) : ℝ) * m ^ (0 + 0 : ℝ)) +
        (X ^ (0 + (4 + (3 * q)) : ℝ) * Y ^ (((-1) + N) + 0 : ℝ) * m ^ ((-1 / 2 : ℝ) + 0 : ℝ)) +
        (X ^ (0 + (2 + q) : ℝ) * Y ^ (((-1) + N) + ((-2) + N) : ℝ) * m ^ ((-1 / 2 : ℝ) + (-1 / 2 : ℝ) : ℝ)) +
        (X ^ (0 + 0 : ℝ) * Y ^ (((-1) + N) + ((-3) + (2 * N)) : ℝ) * m ^ ((-1 / 2 : ℝ) + 0 : ℝ)) +
        (X ^ ((3 + (2 * q)) + (1 + q) + (1 + q) : ℝ) * Y ^ (0 + 0 + 0 : ℝ) * m ^ (0 + 0 + 0 : ℝ)) +
        (X ^ ((3 + (2 * q)) + (1 + q) + (-1 / 2 : ℝ) : ℝ) * Y ^ (0 + 0 + ((-1) + N) : ℝ) * m ^ (0 + 0 + 0 : ℝ)) +
        (X ^ ((3 + (2 * q)) + (-1 / 2 : ℝ) + (1 + q) : ℝ) * Y ^ (0 + ((-1) + N) + 0 : ℝ) * m ^ (0 + 0 + 0 : ℝ)) +
        (X ^ ((3 + (2 * q)) + (-1 / 2 : ℝ) + (-1 / 2 : ℝ) : ℝ) * Y ^ (0 + ((-1) + N) + ((-1) + N) : ℝ) * m ^ (0 + 0 + 0 : ℝ)) +
        (X ^ ((2 + q) + (1 + q) + (1 + q) : ℝ) * Y ^ (((-1) + N) + 0 + 0 : ℝ) * m ^ ((-1 / 2 : ℝ) + 0 + 0 : ℝ)) +
        (X ^ ((2 + q) + (1 + q) + (-1 / 2 : ℝ) : ℝ) * Y ^ (((-1) + N) + 0 + ((-1) + N) : ℝ) * m ^ ((-1 / 2 : ℝ) + 0 + 0 : ℝ)) +
        (X ^ ((2 + q) + (-1 / 2 : ℝ) + (1 + q) : ℝ) * Y ^ (((-1) + N) + ((-1) + N) + 0 : ℝ) * m ^ ((-1 / 2 : ℝ) + 0 + 0 : ℝ)) +
        (X ^ ((2 + q) + (-1 / 2 : ℝ) + (-1 / 2 : ℝ) : ℝ) * Y ^ (((-1) + N) + ((-1) + N) + ((-1) + N) : ℝ) * m ^ ((-1 / 2 : ℝ) + 0 + 0 : ℝ)) +
        (X ^ (0 + (1 + q) + (1 + q) : ℝ) * Y ^ (((-2) + (2 * N)) + 0 + 0 : ℝ) * m ^ (0 + 0 + 0 : ℝ)) +
        (X ^ (0 + (1 + q) + (-1 / 2 : ℝ) : ℝ) * Y ^ (((-2) + (2 * N)) + 0 + ((-1) + N) : ℝ) * m ^ (0 + 0 + 0 : ℝ)) +
        (X ^ (0 + (-1 / 2 : ℝ) + (1 + q) : ℝ) * Y ^ (((-2) + (2 * N)) + ((-1) + N) + 0 : ℝ) * m ^ (0 + 0 + 0 : ℝ)) +
        (X ^ (0 + (-1 / 2 : ℝ) + (-1 / 2 : ℝ) : ℝ) * Y ^ (((-2) + (2 * N)) + ((-1) + N) + ((-1) + N) : ℝ) * m ^ (0 + 0 + 0 : ℝ)) +
        4 * (X ^ ((2 + q) + (1 + q) + (2 + (2 * q)) : ℝ) * Y ^ (0 + 0 + 0 : ℝ) * m ^ (0 + 0 + 0 : ℝ)) +
        4 * (X ^ ((2 + q) + (1 + q) + (-1 / 2 : ℝ) : ℝ) * Y ^ (0 + 0 + ((-2) + N) : ℝ) * m ^ (0 + 0 + 0 : ℝ)) +
        4 * (X ^ ((2 + q) + (-1 / 2 : ℝ) + (2 + (2 * q)) : ℝ) * Y ^ (0 + ((-1) + N) + 0 : ℝ) * m ^ (0 + 0 + 0 : ℝ)) +
        4 * (X ^ ((2 + q) + (-1 / 2 : ℝ) + (-1 / 2 : ℝ) : ℝ) * Y ^ (0 + ((-1) + N) + ((-2) + N) : ℝ) * m ^ (0 + 0 + 0 : ℝ)) +
        4 * (X ^ (0 + (1 + q) + (2 + (2 * q)) : ℝ) * Y ^ (((-1) + (2 * N)) + 0 + 0 : ℝ) * m ^ (0 + 0 + 0 : ℝ)) +
        4 * (X ^ (0 + (1 + q) + (-1 / 2 : ℝ) : ℝ) * Y ^ (((-1) + (2 * N)) + 0 + ((-2) + N) : ℝ) * m ^ (0 + 0 + 0 : ℝ)) +
        4 * (X ^ (0 + (-1 / 2 : ℝ) + (2 + (2 * q)) : ℝ) * Y ^ (((-1) + (2 * N)) + ((-1) + N) + 0 : ℝ) * m ^ (0 + 0 + 0 : ℝ)) +
        4 * (X ^ (0 + (-1 / 2 : ℝ) + (-1 / 2 : ℝ) : ℝ) * Y ^ (((-1) + (2 * N)) + ((-1) + N) + ((-2) + N) : ℝ) * m ^ (0 + 0 + 0 : ℝ)) +
        2 * (X ^ (1 + (2 + (2 * q)) + (2 + (2 * q)) : ℝ) * Y ^ (0 + 0 + 0 : ℝ) * m ^ (0 + 0 + 0 : ℝ)) +
        2 * (X ^ (1 + (2 + (2 * q)) + (-1 / 2 : ℝ) : ℝ) * Y ^ (0 + 0 + ((-2) + N) : ℝ) * m ^ (0 + 0 + 0 : ℝ)) +
        2 * (X ^ (1 + (-1 / 2 : ℝ) + (2 + (2 * q)) : ℝ) * Y ^ (0 + ((-2) + N) + 0 : ℝ) * m ^ (0 + 0 + 0 : ℝ)) +
        2 * (X ^ (1 + (-1 / 2 : ℝ) + (-1 / 2 : ℝ) : ℝ) * Y ^ (0 + ((-2) + N) + ((-2) + N) : ℝ) * m ^ (0 + 0 + 0 : ℝ)) +
        2 * (X ^ (1 + (1 + q) + (3 + (3 * q)) : ℝ) * Y ^ (0 + 0 + 0 : ℝ) * m ^ (0 + 0 + 0 : ℝ)) +
        2 * (X ^ (1 + (1 + q) + (-1 / 2 : ℝ) : ℝ) * Y ^ (0 + 0 + ((-3) + N) : ℝ) * m ^ (0 + 0 + 0 : ℝ)) +
        2 * (X ^ (1 + (1 + q) + (1 + q) : ℝ) * Y ^ (0 + 0 + ((-2) + N) : ℝ) * m ^ (0 + 0 + (-1 / 2 : ℝ) : ℝ)) +
        2 * (X ^ (1 + (-1 / 2 : ℝ) + (3 + (3 * q)) : ℝ) * Y ^ (0 + ((-1) + N) + 0 : ℝ) * m ^ (0 + 0 + 0 : ℝ)) +
        2 * (X ^ (1 + (-1 / 2 : ℝ) + (-1 / 2 : ℝ) : ℝ) * Y ^ (0 + ((-1) + N) + ((-3) + N) : ℝ) * m ^ (0 + 0 + 0 : ℝ)) +
        2 * (X ^ (1 + (-1 / 2 : ℝ) + (1 + q) : ℝ) * Y ^ (0 + ((-1) + N) + ((-2) + N) : ℝ) * m ^ (0 + 0 + (-1 / 2 : ℝ) : ℝ)) := by
      simp only [sub_eq_add_neg, Real.rpow_add hX, Real.rpow_add hY, Real.rpow_add hm,
        Real.rpow_zero, Real.rpow_one, one_mul, mul_one]
      ring
    _ ≤ W + W + W + W + W + W + 2*W + 2*W + 2*W + 2*W + 2*W + 2*W + W + W + W + W + W + W + W + W + W + W + W + W + W + W + W + W + W + W + 4*W + 4*W + 4*W + 4*W + 4*W + 4*W + 4*W + 4*W + 2*W + 2*W + 2*W + 2*W + 2*W + 2*W + 2*W + 2*W + 2*W + 2*W := by
      exact (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add e0 e1) e2) e3) e4) e5) (mul_le_mul_of_nonneg_left e6 (by norm_num : (0 : ℝ) ≤ 2))) (mul_le_mul_of_nonneg_left e7 (by norm_num : (0 : ℝ) ≤ 2))) (mul_le_mul_of_nonneg_left e8 (by norm_num : (0 : ℝ) ≤ 2))) (mul_le_mul_of_nonneg_left e9 (by norm_num : (0 : ℝ) ≤ 2))) (mul_le_mul_of_nonneg_left e10 (by norm_num : (0 : ℝ) ≤ 2))) (mul_le_mul_of_nonneg_left e11 (by norm_num : (0 : ℝ) ≤ 2))) e12) e13) e14) e15) e16) e17) e18) e19) e20) e21) e22) e23) e24) e25) e26) e27) e28) e29) (mul_le_mul_of_nonneg_left e30 (by norm_num : (0 : ℝ) ≤ 4))) (mul_le_mul_of_nonneg_left e31 (by norm_num : (0 : ℝ) ≤ 4))) (mul_le_mul_of_nonneg_left e32 (by norm_num : (0 : ℝ) ≤ 4))) (mul_le_mul_of_nonneg_left e33 (by norm_num : (0 : ℝ) ≤ 4))) (mul_le_mul_of_nonneg_left e34 (by norm_num : (0 : ℝ) ≤ 4))) (mul_le_mul_of_nonneg_left e35 (by norm_num : (0 : ℝ) ≤ 4))) (mul_le_mul_of_nonneg_left e36 (by norm_num : (0 : ℝ) ≤ 4))) (mul_le_mul_of_nonneg_left e37 (by norm_num : (0 : ℝ) ≤ 4))) (mul_le_mul_of_nonneg_left e38 (by norm_num : (0 : ℝ) ≤ 2))) (mul_le_mul_of_nonneg_left e39 (by norm_num : (0 : ℝ) ≤ 2))) (mul_le_mul_of_nonneg_left e40 (by norm_num : (0 : ℝ) ≤ 2))) (mul_le_mul_of_nonneg_left e41 (by norm_num : (0 : ℝ) ≤ 2))) (mul_le_mul_of_nonneg_left e42 (by norm_num : (0 : ℝ) ≤ 2))) (mul_le_mul_of_nonneg_left e43 (by norm_num : (0 : ℝ) ≤ 2))) (mul_le_mul_of_nonneg_left e44 (by norm_num : (0 : ℝ) ≤ 2))) (mul_le_mul_of_nonneg_left e45 (by norm_num : (0 : ℝ) ≤ 2))) (mul_le_mul_of_nonneg_left e46 (by norm_num : (0 : ℝ) ≤ 2))) (mul_le_mul_of_nonneg_left e47 (by norm_num : (0 : ℝ) ≤ 2)))
    _ = _ := by dsimp [W]; ring

end CriticalCollapse.RiiOwnerC
