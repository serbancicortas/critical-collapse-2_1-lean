module

public import CriticalCollapse.Proofs.RiiOwnerC.RadialPolynomialBounds

@[expose] public section
namespace CriticalCollapse.B0ChainARecovery.Prio4
open RiiOwnerC

/-- Quantitative reconstruction of the lapse jet from the cancelled
transport at arXiv v1 L.1861--1813. This scalar estimate keeps all three
printed error powers and uses no bound on an uncancelled matching term. -/
theorem thirdLapse_reconstruction_bound {X Y m q N c κ r L F T I p3 CT CI C3 : ℝ}
    (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 ≤ Y) (hm : 0 < m) (hm1 : m ≤ 1)
    (hq : 0 ≤ q) (hκ : 0 < κ) (hCT : 0 ≤ CT) (hCI : 0 ≤ CI) (hC3 : 0 ≤ C3)
    (hc : |c| ≤ 1) (hr : κ*X ≤ r)
    (hlin : F=L+2*c*p3) (hrec : F=T+I)
    (htrace : |T| ≤ CT*Y^(N-2))
    (hint : |I| ≤ CI*(X^(3*q+3)+Y^(N-2)*m^(-1/2:ℝ)))
    (hphi : |Real.sqrt r*p3| ≤ C3*(X^(3*q+7/2)+Y^(N-3)+
      Y^(N-2)*m^(-1/2:ℝ)*X^(q+3/2))) :
    |L| ≤ (CT+CI+2*(C3*κ^(-1/2:ℝ)))*
      (X^(3*q+3)+Y^(N-2)*m^(-1/2:ℝ)+Y^(N-3)*X^(-1/2:ℝ)) := by
  let CP := C3*κ^(-1/2:ℝ)
  have hCP : 0 ≤ CP := by dsimp [CP]; positivity
  have hmInv : 1 ≤ m^(-1/2:ℝ) := by
    have H := Real.rpow_le_rpow_of_exponent_ge hm hm1 (by norm_num : (-1/2:ℝ) ≤ 0)
    simpa only [Real.rpow_zero] using H
  have hT : |T| ≤ CT*(Y^(N-2)*m^(-1/2:ℝ)) :=
    htrace.trans (by gcongr; exact le_mul_of_one_le_right (by positivity) hmInv)
  have hF : |F| ≤ (CT+CI)*(X^(3*q+3)+Y^(N-2)*m^(-1/2:ℝ)) := by
    rw [hrec]
    apply (abs_add_le _ _).trans
    apply (add_le_add hT hint).trans
    nlinarith only [mul_nonneg hCT (show 0 ≤ X^(3*q+3) by positivity)]
  have H := unweight_sqrt_bound hX hκ hr hphi
  have e1 : X^(-1/2:ℝ)*X^(3*q+7/2)=X^(3*q+3) := by rw [← Real.rpow_add hX]; congr 1; ring
  have e2 : X^(-1/2:ℝ)*X^(q+3/2)=X^(q+1) := by rw [← Real.rpow_add hX]; congr 1; ring
  have hp : |p3| ≤ CP*(X^(3*q+3)+Y^(N-3)*X^(-1/2:ℝ)+Y^(N-2)*m^(-1/2:ℝ)) := by
    have hxpow : X^(q+1) ≤ 1 := Real.rpow_le_one hX.le hX1 (by positivity)
    calc
      _ ≤ CP*(X^(-1/2:ℝ)*X^(3*q+7/2)+Y^(N-3)*X^(-1/2:ℝ)+
          Y^(N-2)*m^(-1/2:ℝ)*(X^(-1/2:ℝ)*X^(q+3/2))) := by
        apply H.trans_eq
        dsimp only [CP]
        ring
      _ = CP*(X^(3*q+3)+Y^(N-3)*X^(-1/2:ℝ)+Y^(N-2)*m^(-1/2:ℝ)*X^(q+1)) := by rw [e1,e2]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hCP
        exact add_le_add le_rfl (by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hxpow
            (show 0 ≤ Y^(N-2)*m^(-1/2:ℝ) by positivity))
  have he : L=F-2*c*p3 := by linarith only [hlin]
  rw [he]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply (add_le_add hF (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 2*|c|))).trans
  have hc' : 2*|c| *CP ≤ 2*CP := by nlinarith only [mul_le_mul_of_nonneg_right hc hCP]
  have Hmul := mul_le_mul_of_nonneg_right hc'
    (show 0 ≤ X^(3*q+3)+Y^(N-3)*X^(-1/2:ℝ)+Y^(N-2)*m^(-1/2:ℝ) by positivity)
  change _ ≤ (CT+CI+2*CP)*_
  nlinarith only [Hmul,mul_nonneg (add_nonneg hCT hCI)
    (show 0 ≤ Y^(N-3)*X^(-1/2:ℝ) by positivity)]

end CriticalCollapse.B0ChainARecovery.Prio4
