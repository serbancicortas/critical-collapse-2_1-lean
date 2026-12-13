module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.B0ChainARecovery.Prio3

/-- Absolute-value algebra for the cancelled lapse transport source at
arXiv v1 L.1852--1813. Each weight is supplied by an already proved source jet;
this helper introduces no graph predecessor or source-data assumption. -/
theorem combinedThird_polynomial_bound
    {C c L ovv z s pu pv pvv pvvv puv puvv rv rvv rvvv ruv ruvv : ℝ}
    {W Z S X P1 P2 P3 U1 U2 H1 H2 H3 R1 R2 : ℝ}
    (hC : 1 ≤ C) (hc : |c| ≤ 1) (hL : |L| ≤ C)
    (hW : 0 ≤ W) (hZ : 0 ≤ Z) (hS : 0 ≤ S) (hX : 0 ≤ X)
    (hP1 : 0 ≤ P1) (hP2 : 0 ≤ P2) (hP3 : 0 ≤ P3)
    (hU1 : 0 ≤ U1) (hU2 : 0 ≤ U2)
    (hH1 : 0 ≤ H1) (hH2 : 0 ≤ H2) (hH3 : 0 ≤ H3)
    (hR1 : 0 ≤ R1) (hR2 : 0 ≤ R2)
    (hovv : |ovv| ≤ C^3*W) (hz : |z| ≤ C*Z) (hs : |s| ≤ C*S)
    (hpu : |pu| ≤ C*X) (hpv : |pv| ≤ C*P1) (hpvv : |pvv| ≤ C*P2)
    (hpvvv : |pvvv| ≤ C*P3) (hpuv : |puv| ≤ C*U1) (hpuvv : |puvv| ≤ C*U2)
    (hrv : |rv| ≤ C*H1) (hrvv : |rvv| ≤ C*H2) (hrvvv : |rvvv| ≤ C*H3)
    (hruv : |ruv| ≤ C*R1) (hruvv : |ruvv| ≤ C*R2) :
    |L*ovv-s*pvvv-(puvv+c*ruvv*z)*pv-(2*puv+2*c*ruv*z)*pvv-
      5*c*rv*z*puvv-4*c*rvv*z*puv-c*rvvv*z*pu| ≤
    C^4*(W+S*P3+(U2+Z*R2)*P1+(2*U1+2*Z*R1)*P2+
      5*Z*H1*U2+4*Z*H2*U1+Z*H3*X) := by
  have hC0 : 0 ≤ C := by linarith only [hC]
  have hC2 : C^2 ≤ C^4 := by nlinarith [sq_nonneg (C^2-1),sq_nonneg (C-1)]
  have hC3 : C^3 ≤ C^4 := by nlinarith [mul_nonneg (pow_nonneg hC0 3) (sub_nonneg.mpr hC)]
  have habs0 := abs_sub (L*ovv) (s*pvvv)
  have habs1 := abs_sub (L*ovv-s*pvvv) ((puvv+c*ruvv*z)*pv)
  have habs2 := abs_sub (L*ovv-s*pvvv-(puvv+c*ruvv*z)*pv) ((2*puv+2*c*ruv*z)*pvv)
  have habs3 := abs_sub (L*ovv-s*pvvv-(puvv+c*ruvv*z)*pv-(2*puv+2*c*ruv*z)*pvv) (5*c*rv*z*puvv)
  have habs4 := abs_sub (L*ovv-s*pvvv-(puvv+c*ruvv*z)*pv-(2*puv+2*c*ruv*z)*pvv-5*c*rv*z*puvv) (4*c*rvv*z*puv)
  have habs5 := abs_sub (L*ovv-s*pvvv-(puvv+c*ruvv*z)*pv-(2*puv+2*c*ruv*z)*pvv-5*c*rv*z*puvv-4*c*rvv*z*puv) (c*rvvv*z*pu)
  have Ha := abs_add_le puvv (c*ruvv*z)
  have Hb := abs_add_le (2*puv) (2*c*ruv*z)
  have HS : |L*ovv-s*pvvv-(puvv+c*ruvv*z)*pv-(2*puv+2*c*ruv*z)*pvv-
      5*c*rv*z*puvv-4*c*rvv*z*puv-c*rvvv*z*pu| ≤
      |L| *|ovv|+|s| *|pvvv|+(|puvv|+|c| *|ruvv| *|z|)*|pv|+
      (2*|puv|+2*|c| *|ruv| *|z|)*|pvv|+
      5*|c| *|rv| *|z| *|puvv|+4*|c| *|rvv| *|z| *|puv|+|c| *|rvvv| *|z| *|pu| := by
    simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
      abs_of_pos (by norm_num : (0:ℝ)<4),abs_of_pos (by norm_num : (0:ℝ)<5)] at habs0 habs1 habs2 habs3 habs4 habs5 Ha Hb
    have ha := mul_le_mul_of_nonneg_right Ha (abs_nonneg pv)
    have hb := mul_le_mul_of_nonneg_right Hb (abs_nonneg pvv)
    linarith only [habs0,habs1,habs2,habs3,habs4,habs5,ha,hb]
  apply HS.trans
  calc
    _ ≤ C*(C^3*W)+(C*S)*(C*P3)+(C*U2+1*(C*R2)*(C*Z))*(C*P1)+
        (2*(C*U1)+2*1*(C*R1)*(C*Z))*(C*P2)+
        5*1*(C*H1)*(C*Z)*(C*U2)+4*1*(C*H2)*(C*Z)*(C*U1)+1*(C*H3)*(C*Z)*(C*X) := by
      gcongr
    _ = C^4*W+C^2*(S*P3+U2*P1+2*U1*P2)+
        C^3*(Z*R2*P1+2*Z*R1*P2+5*Z*H1*U2+4*Z*H2*U1+Z*H3*X) := by ring
    _ ≤ C^4*W+C^4*(S*P3+U2*P1+2*U1*P2)+
        C^4*(Z*R2*P1+2*Z*R1*P2+5*Z*H1*U2+4*Z*H2*U1+Z*H3*X) := by gcongr
    _ = _ := by ring

end CriticalCollapse.B0ChainARecovery.Prio3
