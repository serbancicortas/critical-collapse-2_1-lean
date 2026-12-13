module

public import CriticalCollapse.Proofs.RiiOwnerC.MonomialComparison
public import CriticalCollapse.Proofs.RiiOwnerB.MovingSourceIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

@[expose] public section

namespace CriticalCollapse.RiiOwnerC

open Set MeasureTheory

/-- Dominating power for #lapse-second-derivatives, arXiv v1 L.1813:
all five differentiated lapse-source weights are dominated by X^(-7/8).
This exponent is strictly integrable at the excluded corner, including n=4. -/
theorem lapseSecond_kernel_majorant (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K*m^((6*N-1)/(4*N^2))) :
    let q := (2*N-1)/(2*N)
    X^(2*q+1)+X^q*Y^(N-1)*m^(-1/2:ℝ)+X^(-2:ℝ)*Y^(2*N-2)+
      2*X^(q-1/2)*Y^(N-1)+X^(-3/2:ℝ)*Y^(N-2) ≤
        6*(1+K)^(2*N)*X^(-7/8:ℝ) := by
  intro q
  let β := (6*N-1)/(4*N^2)
  have hq : 7/8 ≤ q := by
    dsimp [q]
    rw [le_div_iff₀ (by positivity : (0:ℝ)<2*N)]
    linarith
  have hβ : 0 < β := by dsimp [β]; exact div_pos (by linarith) (by positivity)
  have hβcap : β ≤ 3/8 := by
    dsimp [β]
    rw [div_le_iff₀ (by positivity : (0:ℝ)<4*N^2)]
    nlinarith [sq_nonneg (N-4)]
  have hNB : 1 ≤ (N-1)*β := by
    dsimp [β]
    rw [← mul_div_assoc,le_div_iff₀ (by positivity : (0:ℝ)<4*N^2)]
    nlinarith [mul_nonneg (by linarith : 0 ≤ N-4) (by linarith : 0 ≤ 2*N+1)]
  have hmono (a b d : ℝ) (hb : 0 ≤ b) (hcap : b ≤ 2*N)
      (he : 0 ≤ β*b+d) (ha : -7/8 ≤ a+β*b+d) :
      X^a*Y^b*m^d ≤ (1+K)^(2*N)*X^(-7/8:ℝ) := by
    have H := monomial_le_common (a:=a) (b:=b) (d:=d)
      (A:=(-7/8)) (B:=0) (D:=0) (L:=2*N)
      hX hX1 hY hm hmX hK hcurve hb
      (by simpa only [sub_zero] using he)
      (by simpa only [sub_zero,add_assoc] using ha)
      (by simpa only [sub_zero] using hcap)
    simpa only [Real.rpow_zero,mul_one] using H
  have e0 := hmono (2*q+1) 0 0 (by norm_num) (by linarith)
    (by norm_num) (by linarith only [hq])
  have e1 := hmono q (N-1) (-1/2) (by linarith) (by linarith)
    (by nlinarith only [hNB]) (by nlinarith only [hNB,hq])
  have e2 := hmono (-2) (2*N-2) 0 (by linarith) (by linarith)
    (by nlinarith only [hNB]) (by nlinarith only [hNB])
  have e3 := hmono (q-1/2) (N-1) 0 (by linarith) (by linarith)
    (by nlinarith only [hNB]) (by nlinarith only [hNB,hq])
  have e4 := hmono (-3/2) (N-2) 0 (by linarith) (by linarith)
    (by nlinarith only [hNB,hβcap]) (by nlinarith only [hNB,hβcap])
  simp only [Real.rpow_zero,mul_one] at e0 e1 e2 e3 e4
  nlinarith only [e0,e1,e2,e3,e4]

end CriticalCollapse.RiiOwnerC
