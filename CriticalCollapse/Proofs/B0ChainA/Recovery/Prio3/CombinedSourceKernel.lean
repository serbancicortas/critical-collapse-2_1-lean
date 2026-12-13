module

public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio3.CombinedPolynomial
public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio3.CombinedKernel

@[expose] public section
namespace CriticalCollapse.B0ChainARecovery.Prio3

/-- Full scalar composition of the cancelled source polynomial and its
integrable kernel at arXiv v1 L.1852--1813. -/
theorem combinedThird_source_kernel (N : ℝ) (hN : 4 ≤ N)
    {X Y m K B c L ovv z s pu pv pvv pvvv puv puvv rv rvv rvvv ruv ruvv : ℝ}
    (hc : c^2=(2*N-1)/(2*N)) (hcn : |c| ≤ 1)
    (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y) (hm : 0 < m) (hmX : m ≤ X)
    (hK : 0 < K) (hcurve : Y ≤ K*m^((6*N-1)/(4*N^2))) (hB : 1 ≤ B) (hL : |L| ≤ B)
    (hovv : |ovv| ≤ B^3*(X^(c^2)*(X^(2*c^2+2)+Y^(N-2)*m^(-1/2:ℝ)+(X^(c^2+1)+Y^(N-1)*m^(-1/2:ℝ))^2)))
    (hz : |z| ≤ B*(X^(-1:ℝ)))
    (hs : |s| ≤ B*(X^((6*N-1)/(4*N^2)-1)))
    (hpu : |pu| ≤ B*(X^(-1:ℝ)))
    (hpv : |pv| ≤ B*(X^(c^2+1)+Y^(N-1)*X^(-1/2:ℝ)))
    (hpvv : |pvv| ≤ B*(X^(2*c^2+2)+Y^(N-2)*X^(-1/2:ℝ)))
    (hpvvv : |pvvv| ≤ B*(X^(3*c^2+3)+Y^(N-3)*X^(-1/2:ℝ)+Y^(N-2)*m^(-1/2:ℝ)*X^(c^2+1)))
    (hpuv : |puv| ≤ B*(X^(c^2)+Y^(N-1)*X^(-3/2:ℝ)))
    (hpuvv : |puvv| ≤ B*(X^(2*c^2+1)+Y^(N-2)*X^(-3/2:ℝ)))
    (hrv : |rv| ≤ B*(X^(c^2+2)+Y^(2*N-1)))
    (hrvv : |rvv| ≤ B*(X^(2*c^2+3)+Y^(N-1)*m^(-1/2:ℝ)*X^(c^2+2)+Y^(2*N-2)))
    (hrvvv : |rvvv| ≤ B*(X^(3*c^2+4)+Y^(N-2)*m^(-1/2:ℝ)*X^(c^2+2)+Y^(2*N-3)))
    (hruv : |ruv| ≤ B*(X^(c^2+1)))
    (hruvv : |ruvv| ≤ B*(X^(2*c^2+2)+Y^(N-1)*m^(-1/2:ℝ)*X^(c^2+1)))
    : |L*ovv-s*pvvv-(puvv+c*ruvv*z)*pv-(2*puv+2*c*ruv*z)*pvv-
      5*c*rv*z*puvv-4*c*rvv*z*puv-c*rvvv*z*pu| ≤
      (B^4*76*(1+K)^(4*N))*(X^(3*c^2+2)+Y^(N-2)*m^(-1/2:ℝ)+
        X^(-3/2:ℝ)*Y^(N-2)+X^((6*N-1)/(4*N^2)-3/2)*Y^(N-3)) := by
  have Hpoly := combinedThird_polynomial_bound hB hcn hL
    (W:=X^(c^2)*(X^(2*c^2+2)+Y^(N-2)*m^(-1/2:ℝ)+(X^(c^2+1)+Y^(N-1)*m^(-1/2:ℝ))^2))
    (Z:=X^(-1:ℝ))
    (S:=X^((6*N-1)/(4*N^2)-1))
    (X:=X^(-1:ℝ))
    (P1:=X^(c^2+1)+Y^(N-1)*X^(-1/2:ℝ))
    (P2:=X^(2*c^2+2)+Y^(N-2)*X^(-1/2:ℝ))
    (P3:=X^(3*c^2+3)+Y^(N-3)*X^(-1/2:ℝ)+Y^(N-2)*m^(-1/2:ℝ)*X^(c^2+1))
    (U1:=X^(c^2)+Y^(N-1)*X^(-3/2:ℝ))
    (U2:=X^(2*c^2+1)+Y^(N-2)*X^(-3/2:ℝ))
    (H1:=X^(c^2+2)+Y^(2*N-1))
    (H2:=X^(2*c^2+3)+Y^(N-1)*m^(-1/2:ℝ)*X^(c^2+2)+Y^(2*N-2))
    (H3:=X^(3*c^2+4)+Y^(N-2)*m^(-1/2:ℝ)*X^(c^2+2)+Y^(2*N-3))
    (R1:=X^(c^2+1))
    (R2:=X^(2*c^2+2)+Y^(N-1)*m^(-1/2:ℝ)*X^(c^2+1))
    (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    hovv hz hs hpu hpv hpvv hpvvv hpuv hpuvv hrv hrvv hrvvv hruv hruvv
  have Hw := combinedThird_kernel_weights N hN hX hX1 hY hm hmX hK hcurve
  simp only [← hc] at Hw
  apply Hpoly.trans
  have h1 : X^(-1:ℝ)*X^(2*c^2+2)=X^(2*c^2+1) := by
    rw [← Real.rpow_add hX]; congr 1; ring
  have h2 : X^(-1:ℝ)*X^(c^2+1)=X^(c^2) := by
    rw [← Real.rpow_add hX]; congr 1; ring
  have h3 : X^(-1:ℝ)*X^(-1:ℝ)=X^(-2:ℝ) := by
    rw [← Real.rpow_add hX]; norm_num
  have eR2 : X^(-1:ℝ)*(X^(2*c^2+2)+Y^(N-1)*m^(-1/2:ℝ)*X^(c^2+1)) =
      X^(2*c^2+1)+Y^(N-1)*m^(-1/2:ℝ)*X^(c^2) := by
    linear_combination h1+(Y^(N-1)*m^(-1/2:ℝ))*h2
  rw [eR2,show 2*X^(-1:ℝ)*X^(c^2+1)=2*(X^(-1:ℝ)*X^(c^2+1)) by ring,h2]
  have HE (H : ℝ) : X^(-1:ℝ)*H*X^(-1:ℝ)=H*X^(-2:ℝ) := by
    linear_combination H*h3
  rw [HE]
  have Htotal := mul_le_mul_of_nonneg_left Hw (pow_nonneg (by linarith only [hB] : 0 ≤ B) 4)
  convert Htotal using 1 <;> ring

end CriticalCollapse.B0ChainARecovery.Prio3
