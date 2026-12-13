module

public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio3.CombinedKernelTermsA
public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio3.CombinedKernelTermsB
public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio3.CombinedKernelTermsC

@[expose] public section
namespace CriticalCollapse.B0ChainARecovery.Prio3
open RiiOwnerC

/-- Quantitative source weights for the cancelled transport equation at
arXiv v1 L.1852--1813: all seven polynomial groups have an integrable four-term
kernel. This is an analytic comparison, not a source-data hypothesis. -/
theorem combinedThird_kernel_weights (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K*m^((6*N-1)/(4*N^2))) :
    let q := (2*N-1)/(2*N)
    let beta := (6*N-1)/(4*N^2)
    X^q*(X^(2*q+2)+Y^(N-2)*m^(-1/2:ℝ)+(X^(q+1)+Y^(N-1)*m^(-1/2:ℝ))^2)+
      X^(beta-1)*(X^(3*q+3)+Y^(N-3)*X^(-1/2:ℝ)+Y^(N-2)*m^(-1/2:ℝ)*X^(q+1))+
      (X^(2*q+1)+Y^(N-2)*X^(-3/2:ℝ)+X^(2*q+1)+Y^(N-1)*m^(-1/2:ℝ)*X^q)*
        (X^(q+1)+Y^(N-1)*X^(-1/2:ℝ))+
      (2*(X^q+Y^(N-1)*X^(-3/2:ℝ))+2*X^q)*(X^(2*q+2)+Y^(N-2)*X^(-1/2:ℝ))+
      5*(X^(q+2)+Y^(2*N-1))*X^(-1:ℝ)*(X^(2*q+1)+Y^(N-2)*X^(-3/2:ℝ))+
      4*(X^(2*q+3)+Y^(N-1)*m^(-1/2:ℝ)*X^(q+2)+Y^(2*N-2))*X^(-1:ℝ)*(X^q+Y^(N-1)*X^(-3/2:ℝ))+
      (X^(3*q+4)+Y^(N-2)*m^(-1/2:ℝ)*X^(q+2)+Y^(2*N-3))*X^(-2:ℝ) ≤
      76*(1+K)^(4*N)*(X^(3*q+2)+Y^(N-2)*m^(-1/2:ℝ)+X^(-3/2:ℝ)*Y^(N-2)+X^(beta-3/2)*Y^(N-3)) := by
  intro q beta
  have hz : 0 ≤ N-4 := by linarith
  have hN0 : N ≠ 0 := by linarith
  obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12⟩ := combinedKernel_termsA N hN hX hX1 hY hm hmX hK hcurve
  obtain ⟨e13,e14,e15,e16,e17,e18,e19,e20,e21,e22,e23,e24,e25⟩ := combinedKernel_termsB N hN hX hX1 hY hm hmX hK hcurve
  obtain ⟨e26,e27,e28,e29,e30,e31,e32,e33,e34,e35,e36,e37⟩ := combinedKernel_termsC N hN hX hX1 hY hm hmX hK hcurve
  calc
    _ = 1*(X^((q + (2 + (2 * q))):ℝ)*Y^((0 + 0):ℝ)*m^((0 + 0):ℝ)) +
      1*(X^((q + 0):ℝ)*Y^((0 + (-2 + N)):ℝ)*m^((0 + (-1/2:ℝ)):ℝ)) +
      1*(X^((q + (1 + q) + (1 + q)):ℝ)*Y^((0 + 0 + 0):ℝ)*m^((0 + 0 + 0):ℝ)) +
      1*(X^((q + (1 + q) + 0):ℝ)*Y^((0 + 0 + (-1 + N)):ℝ)*m^((0 + 0 + (-1/2:ℝ)):ℝ)) +
      1*(X^((q + 0 + (1 + q)):ℝ)*Y^((0 + (-1 + N) + 0):ℝ)*m^((0 + (-1/2:ℝ) + 0):ℝ)) +
      1*(X^((q + 0 + 0):ℝ)*Y^((0 + (-1 + N) + (-1 + N)):ℝ)*m^((0 + (-1/2:ℝ) + (-1/2:ℝ)):ℝ)) +
      1*(X^(((-1 + beta) + (3 + (3 * q))):ℝ)*Y^((0 + 0):ℝ)*m^((0 + 0):ℝ)) +
      1*(X^(((-1 + beta) + (-1/2:ℝ)):ℝ)*Y^((0 + (-3 + N)):ℝ)*m^((0 + 0):ℝ)) +
      1*(X^(((-1 + beta) + (1 + q)):ℝ)*Y^((0 + (-2 + N)):ℝ)*m^((0 + (-1/2:ℝ)):ℝ)) +
      1*(X^(((1 + (2 * q)) + (1 + q)):ℝ)*Y^((0 + 0):ℝ)*m^((0 + 0):ℝ)) +
      1*(X^(((1 + (2 * q)) + (-1/2:ℝ)):ℝ)*Y^((0 + (-1 + N)):ℝ)*m^((0 + 0):ℝ)) +
      1*(X^(((-3/2:ℝ) + (1 + q)):ℝ)*Y^(((-2 + N) + 0):ℝ)*m^((0 + 0):ℝ)) +
      1*(X^(((-3/2:ℝ) + (-1/2:ℝ)):ℝ)*Y^(((-2 + N) + (-1 + N)):ℝ)*m^((0 + 0):ℝ)) +
      1*(X^(((1 + (2 * q)) + (1 + q)):ℝ)*Y^((0 + 0):ℝ)*m^((0 + 0):ℝ)) +
      1*(X^(((1 + (2 * q)) + (-1/2:ℝ)):ℝ)*Y^((0 + (-1 + N)):ℝ)*m^((0 + 0):ℝ)) +
      1*(X^((q + (1 + q)):ℝ)*Y^(((-1 + N) + 0):ℝ)*m^(((-1/2:ℝ) + 0):ℝ)) +
      1*(X^((q + (-1/2:ℝ)):ℝ)*Y^(((-1 + N) + (-1 + N)):ℝ)*m^(((-1/2:ℝ) + 0):ℝ)) +
      2*(X^((q + (2 + (2 * q))):ℝ)*Y^((0 + 0):ℝ)*m^((0 + 0):ℝ)) +
      2*(X^((q + (-1/2:ℝ)):ℝ)*Y^((0 + (-2 + N)):ℝ)*m^((0 + 0):ℝ)) +
      2*(X^(((-3/2:ℝ) + (2 + (2 * q))):ℝ)*Y^(((-1 + N) + 0):ℝ)*m^((0 + 0):ℝ)) +
      2*(X^(((-3/2:ℝ) + (-1/2:ℝ)):ℝ)*Y^(((-1 + N) + (-2 + N)):ℝ)*m^((0 + 0):ℝ)) +
      1*(X^((q + (2 + (2 * q))):ℝ)*Y^((0 + 0):ℝ)*m^((0 + 0):ℝ)) +
      1*(X^((q + (-1/2:ℝ)):ℝ)*Y^((0 + (-2 + N)):ℝ)*m^((0 + 0):ℝ)) +
      1*(X^((q + (2 + (2 * q))):ℝ)*Y^((0 + 0):ℝ)*m^((0 + 0):ℝ)) +
      1*(X^((q + (-1/2:ℝ)):ℝ)*Y^((0 + (-2 + N)):ℝ)*m^((0 + 0):ℝ)) +
      5*(X^(((2 + q) + -1 + (1 + (2 * q))):ℝ)*Y^((0 + 0 + 0):ℝ)*m^((0 + 0 + 0):ℝ)) +
      5*(X^(((2 + q) + -1 + (-3/2:ℝ)):ℝ)*Y^((0 + 0 + (-2 + N)):ℝ)*m^((0 + 0 + 0):ℝ)) +
      5*(X^((0 + -1 + (1 + (2 * q))):ℝ)*Y^(((-1 + (2 * N)) + 0 + 0):ℝ)*m^((0 + 0 + 0):ℝ)) +
      5*(X^((0 + -1 + (-3/2:ℝ)):ℝ)*Y^(((-1 + (2 * N)) + 0 + (-2 + N)):ℝ)*m^((0 + 0 + 0):ℝ)) +
      4*(X^(((3 + (2 * q)) + -1 + q):ℝ)*Y^((0 + 0 + 0):ℝ)*m^((0 + 0 + 0):ℝ)) +
      4*(X^(((3 + (2 * q)) + -1 + (-3/2:ℝ)):ℝ)*Y^((0 + 0 + (-1 + N)):ℝ)*m^((0 + 0 + 0):ℝ)) +
      4*(X^(((2 + q) + -1 + q):ℝ)*Y^(((-1 + N) + 0 + 0):ℝ)*m^(((-1/2:ℝ) + 0 + 0):ℝ)) +
      4*(X^(((2 + q) + -1 + (-3/2:ℝ)):ℝ)*Y^(((-1 + N) + 0 + (-1 + N)):ℝ)*m^(((-1/2:ℝ) + 0 + 0):ℝ)) +
      4*(X^((0 + -1 + q):ℝ)*Y^(((-2 + (2 * N)) + 0 + 0):ℝ)*m^((0 + 0 + 0):ℝ)) +
      4*(X^((0 + -1 + (-3/2:ℝ)):ℝ)*Y^(((-2 + (2 * N)) + 0 + (-1 + N)):ℝ)*m^((0 + 0 + 0):ℝ)) +
      1*(X^(((4 + (3 * q)) + -2):ℝ)*Y^((0 + 0):ℝ)*m^((0 + 0):ℝ)) +
      1*(X^(((2 + q) + -2):ℝ)*Y^(((-2 + N) + 0):ℝ)*m^(((-1/2:ℝ) + 0):ℝ)) +
      1*(X^((0 + -2):ℝ)*Y^(((-3 + (2 * N)) + 0):ℝ)*m^((0 + 0):ℝ)) := by
      simp only [sub_eq_add_neg,Real.rpow_add hX,Real.rpow_add hY,Real.rpow_add hm,
        Real.rpow_zero,Real.rpow_one,one_mul,mul_one]
      ring
    _ ≤ 1*((1+K)^(4*N)*(X^(3*q+2)+Y^(N-2)*m^(-1/2:ℝ)+X^(-3/2:ℝ)*Y^(N-2)+X^(beta-3/2)*Y^(N-3))) + 1*((1+K)^(4*N)*(X^(3*q+2)+Y^(N-2)*m^(-1/2:ℝ)+X^(-3/2:ℝ)*Y^(N-2)+X^(beta-3/2)*Y^(N-3))) + 1*((1+K)^(4*N)*(X^(3*q+2)+Y^(N-2)*m^(-1/2:ℝ)+X^(-3/2:ℝ)*Y^(N-2)+X^(beta-3/2)*Y^(N-3))) + 1*((1+K)^(4*N)*(X^(3*q+2)+Y^(N-2)*m^(-1/2:ℝ)+X^(-3/2:ℝ)*Y^(N-2)+X^(beta-3/2)*Y^(N-3))) + 1*((1+K)^(4*N)*(X^(3*q+2)+Y^(N-2)*m^(-1/2:ℝ)+X^(-3/2:ℝ)*Y^(N-2)+X^(beta-3/2)*Y^(N-3))) + 1*((1+K)^(4*N)*(X^(3*q+2)+Y^(N-2)*m^(-1/2:ℝ)+X^(-3/2:ℝ)*Y^(N-2)+X^(beta-3/2)*Y^(N-3))) + 1*((1+K)^(4*N)*(X^(3*q+2)+Y^(N-2)*m^(-1/2:ℝ)+X^(-3/2:ℝ)*Y^(N-2)+X^(beta-3/2)*Y^(N-3))) + 1*((1+K)^(4*N)*(X^(3*q+2)+Y^(N-2)*m^(-1/2:ℝ)+X^(-3/2:ℝ)*Y^(N-2)+X^(beta-3/2)*Y^(N-3))) + 1*((1+K)^(4*N)*(X^(3*q+2)+Y^(N-2)*m^(-1/2:ℝ)+X^(-3/2:ℝ)*Y^(N-2)+X^(beta-3/2)*Y^(N-3))) + 1*((1+K)^(4*N)*(X^(3*q+2)+Y^(N-2)*m^(-1/2:ℝ)+X^(-3/2:ℝ)*Y^(N-2)+X^(beta-3/2)*Y^(N-3))) + 1*((1+K)^(4*N)*(X^(3*q+2)+Y^(N-2)*m^(-1/2:ℝ)+X^(-3/2:ℝ)*Y^(N-2)+X^(beta-3/2)*Y^(N-3))) + 1*((1+K)^(4*N)*(X^(3*q+2)+Y^(N-2)*m^(-1/2:ℝ)+X^(-3/2:ℝ)*Y^(N-2)+X^(beta-3/2)*Y^(N-3))) + 1*((1+K)^(4*N)*(X^(3*q+2)+Y^(N-2)*m^(-1/2:ℝ)+X^(-3/2:ℝ)*Y^(N-2)+X^(beta-3/2)*Y^(N-3))) + 1*((1+K)^(4*N)*(X^(3*q+2)+Y^(N-2)*m^(-1/2:ℝ)+X^(-3/2:ℝ)*Y^(N-2)+X^(beta-3/2)*Y^(N-3))) + 1*((1+K)^(4*N)*(X^(3*q+2)+Y^(N-2)*m^(-1/2:ℝ)+X^(-3/2:ℝ)*Y^(N-2)+X^(beta-3/2)*Y^(N-3))) + 1*((1+K)^(4*N)*(X^(3*q+2)+Y^(N-2)*m^(-1/2:ℝ)+X^(-3/2:ℝ)*Y^(N-2)+X^(beta-3/2)*Y^(N-3))) + 1*((1+K)^(4*N)*(X^(3*q+2)+Y^(N-2)*m^(-1/2:ℝ)+X^(-3/2:ℝ)*Y^(N-2)+X^(beta-3/2)*Y^(N-3))) + 2*((1+K)^(4*N)*(X^(3*q+2)+Y^(N-2)*m^(-1/2:ℝ)+X^(-3/2:ℝ)*Y^(N-2)+X^(beta-3/2)*Y^(N-3))) + 2*((1+K)^(4*N)*(X^(3*q+2)+Y^(N-2)*m^(-1/2:ℝ)+X^(-3/2:ℝ)*Y^(N-2)+X^(beta-3/2)*Y^(N-3))) + 2*((1+K)^(4*N)*(X^(3*q+2)+Y^(N-2)*m^(-1/2:ℝ)+X^(-3/2:ℝ)*Y^(N-2)+X^(beta-3/2)*Y^(N-3))) + 2*((1+K)^(4*N)*(X^(3*q+2)+Y^(N-2)*m^(-1/2:ℝ)+X^(-3/2:ℝ)*Y^(N-2)+X^(beta-3/2)*Y^(N-3))) + 1*((1+K)^(4*N)*(X^(3*q+2)+Y^(N-2)*m^(-1/2:ℝ)+X^(-3/2:ℝ)*Y^(N-2)+X^(beta-3/2)*Y^(N-3))) + 1*((1+K)^(4*N)*(X^(3*q+2)+Y^(N-2)*m^(-1/2:ℝ)+X^(-3/2:ℝ)*Y^(N-2)+X^(beta-3/2)*Y^(N-3))) + 1*((1+K)^(4*N)*(X^(3*q+2)+Y^(N-2)*m^(-1/2:ℝ)+X^(-3/2:ℝ)*Y^(N-2)+X^(beta-3/2)*Y^(N-3))) + 1*((1+K)^(4*N)*(X^(3*q+2)+Y^(N-2)*m^(-1/2:ℝ)+X^(-3/2:ℝ)*Y^(N-2)+X^(beta-3/2)*Y^(N-3))) + 5*((1+K)^(4*N)*(X^(3*q+2)+Y^(N-2)*m^(-1/2:ℝ)+X^(-3/2:ℝ)*Y^(N-2)+X^(beta-3/2)*Y^(N-3))) + 5*((1+K)^(4*N)*(X^(3*q+2)+Y^(N-2)*m^(-1/2:ℝ)+X^(-3/2:ℝ)*Y^(N-2)+X^(beta-3/2)*Y^(N-3))) + 5*((1+K)^(4*N)*(X^(3*q+2)+Y^(N-2)*m^(-1/2:ℝ)+X^(-3/2:ℝ)*Y^(N-2)+X^(beta-3/2)*Y^(N-3))) + 5*((1+K)^(4*N)*(X^(3*q+2)+Y^(N-2)*m^(-1/2:ℝ)+X^(-3/2:ℝ)*Y^(N-2)+X^(beta-3/2)*Y^(N-3))) + 4*((1+K)^(4*N)*(X^(3*q+2)+Y^(N-2)*m^(-1/2:ℝ)+X^(-3/2:ℝ)*Y^(N-2)+X^(beta-3/2)*Y^(N-3))) + 4*((1+K)^(4*N)*(X^(3*q+2)+Y^(N-2)*m^(-1/2:ℝ)+X^(-3/2:ℝ)*Y^(N-2)+X^(beta-3/2)*Y^(N-3))) + 4*((1+K)^(4*N)*(X^(3*q+2)+Y^(N-2)*m^(-1/2:ℝ)+X^(-3/2:ℝ)*Y^(N-2)+X^(beta-3/2)*Y^(N-3))) + 4*((1+K)^(4*N)*(X^(3*q+2)+Y^(N-2)*m^(-1/2:ℝ)+X^(-3/2:ℝ)*Y^(N-2)+X^(beta-3/2)*Y^(N-3))) + 4*((1+K)^(4*N)*(X^(3*q+2)+Y^(N-2)*m^(-1/2:ℝ)+X^(-3/2:ℝ)*Y^(N-2)+X^(beta-3/2)*Y^(N-3))) + 4*((1+K)^(4*N)*(X^(3*q+2)+Y^(N-2)*m^(-1/2:ℝ)+X^(-3/2:ℝ)*Y^(N-2)+X^(beta-3/2)*Y^(N-3))) + 1*((1+K)^(4*N)*(X^(3*q+2)+Y^(N-2)*m^(-1/2:ℝ)+X^(-3/2:ℝ)*Y^(N-2)+X^(beta-3/2)*Y^(N-3))) + 1*((1+K)^(4*N)*(X^(3*q+2)+Y^(N-2)*m^(-1/2:ℝ)+X^(-3/2:ℝ)*Y^(N-2)+X^(beta-3/2)*Y^(N-3))) + 1*((1+K)^(4*N)*(X^(3*q+2)+Y^(N-2)*m^(-1/2:ℝ)+X^(-3/2:ℝ)*Y^(N-2)+X^(beta-3/2)*Y^(N-3))) := by
      exact (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left e0 (by norm_num : (0:ℝ) ≤ 1)) (mul_le_mul_of_nonneg_left e1 (by norm_num : (0:ℝ) ≤ 1))) (mul_le_mul_of_nonneg_left e2 (by norm_num : (0:ℝ) ≤ 1))) (mul_le_mul_of_nonneg_left e3 (by norm_num : (0:ℝ) ≤ 1))) (mul_le_mul_of_nonneg_left e4 (by norm_num : (0:ℝ) ≤ 1))) (mul_le_mul_of_nonneg_left e5 (by norm_num : (0:ℝ) ≤ 1))) (mul_le_mul_of_nonneg_left e6 (by norm_num : (0:ℝ) ≤ 1))) (mul_le_mul_of_nonneg_left e7 (by norm_num : (0:ℝ) ≤ 1))) (mul_le_mul_of_nonneg_left e8 (by norm_num : (0:ℝ) ≤ 1))) (mul_le_mul_of_nonneg_left e9 (by norm_num : (0:ℝ) ≤ 1))) (mul_le_mul_of_nonneg_left e10 (by norm_num : (0:ℝ) ≤ 1))) (mul_le_mul_of_nonneg_left e11 (by norm_num : (0:ℝ) ≤ 1))) (mul_le_mul_of_nonneg_left e12 (by norm_num : (0:ℝ) ≤ 1))) (mul_le_mul_of_nonneg_left e13 (by norm_num : (0:ℝ) ≤ 1))) (mul_le_mul_of_nonneg_left e14 (by norm_num : (0:ℝ) ≤ 1))) (mul_le_mul_of_nonneg_left e15 (by norm_num : (0:ℝ) ≤ 1))) (mul_le_mul_of_nonneg_left e16 (by norm_num : (0:ℝ) ≤ 1))) (mul_le_mul_of_nonneg_left e17 (by norm_num : (0:ℝ) ≤ 2))) (mul_le_mul_of_nonneg_left e18 (by norm_num : (0:ℝ) ≤ 2))) (mul_le_mul_of_nonneg_left e19 (by norm_num : (0:ℝ) ≤ 2))) (mul_le_mul_of_nonneg_left e20 (by norm_num : (0:ℝ) ≤ 2))) (mul_le_mul_of_nonneg_left e21 (by norm_num : (0:ℝ) ≤ 1))) (mul_le_mul_of_nonneg_left e22 (by norm_num : (0:ℝ) ≤ 1))) (mul_le_mul_of_nonneg_left e23 (by norm_num : (0:ℝ) ≤ 1))) (mul_le_mul_of_nonneg_left e24 (by norm_num : (0:ℝ) ≤ 1))) (mul_le_mul_of_nonneg_left e25 (by norm_num : (0:ℝ) ≤ 5))) (mul_le_mul_of_nonneg_left e26 (by norm_num : (0:ℝ) ≤ 5))) (mul_le_mul_of_nonneg_left e27 (by norm_num : (0:ℝ) ≤ 5))) (mul_le_mul_of_nonneg_left e28 (by norm_num : (0:ℝ) ≤ 5))) (mul_le_mul_of_nonneg_left e29 (by norm_num : (0:ℝ) ≤ 4))) (mul_le_mul_of_nonneg_left e30 (by norm_num : (0:ℝ) ≤ 4))) (mul_le_mul_of_nonneg_left e31 (by norm_num : (0:ℝ) ≤ 4))) (mul_le_mul_of_nonneg_left e32 (by norm_num : (0:ℝ) ≤ 4))) (mul_le_mul_of_nonneg_left e33 (by norm_num : (0:ℝ) ≤ 4))) (mul_le_mul_of_nonneg_left e34 (by norm_num : (0:ℝ) ≤ 4))) (mul_le_mul_of_nonneg_left e35 (by norm_num : (0:ℝ) ≤ 1))) (mul_le_mul_of_nonneg_left e36 (by norm_num : (0:ℝ) ≤ 1))) (mul_le_mul_of_nonneg_left e37 (by norm_num : (0:ℝ) ≤ 1)))
    _ = _ := by ring

end CriticalCollapse.B0ChainARecovery.Prio3
