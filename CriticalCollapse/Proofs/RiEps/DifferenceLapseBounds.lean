module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.RiEps

/-- Graph node RIE-DU (RIEOPEN-CLOSE §4.3, Step 3): the six scalar
products and the squared-lapse product difference have the integrable
U^-3 X^(1+theta) source weight. W and T stand for X^(1/2) and X^theta;
the scale gain is retained in A*U^2. This is a numerical helper. -/
theorem lapseDifference_secondU_source_algebra
    {B U W T A eps theta k ydu du pvE puvE y a pu au yv pv puv
      dO luE O dlu : ℝ}
    (hB : 0 ≤ B) (hU : 0 < U) (hU1 : U ≤ 1) (hW : 1 ≤ W) (hT : 1 ≤ T)
    (he : 0 ≤ eps) (he1 : eps ≤ 1) (ht : 0 < theta) (ht1 : theta ≤ 1)
    (hA : A*U^2 ≤ B*W^2) (hk : |k| ≤ B)
    (hydu : |ydu| ≤ B*(eps/theta)/U^2*W*T)
    (hdu : |du| ≤ B*eps) (hpvE : |pvE| ≤ B/U*W)
    (hpuvE : |puvE| ≤ B/U^2*W) (hy : |y| ≤ B/U^2*W)
    (ha : |a| ≤ B*(eps/theta)/U*W*T) (hpu : |pu| ≤ B/U)
    (hau : |au| ≤ B*(eps/theta)/U^2*W*T)
    (hyv : |yv| ≤ B/U^2*W) (hpv : |pv| ≤ B/U*W)
    (hpuv : |puv| ≤ B/U^2*W)
    (hdO : |dO| ≤ B*(eps/theta)*A*T) (hluE : |luE| ≤ B/U)
    (hO : |O| ≤ B*A) (hdlu : |dlu| ≤ B*eps/U) :
    |-(ydu*pvE+du*puvE+(1-eps)*(y*a+pu*au)-
        eps*(2-eps)*(yv*pv+pu*puv))+k*(dO*luE+O*dlu)| ≤
      (8*B^2+2*B^4)*(eps/theta)/U^3*W^2*T := by
  have hW0 : 0 ≤ W := le_trans (by norm_num) hW
  have hT0 : 0 ≤ T := le_trans (by norm_num) hT
  have he' : eps ≤ eps/theta := (le_div_iff₀ ht).2
    (by nlinarith only [mul_nonneg he (sub_nonneg.mpr ht1)])
  have hW2 : W ≤ W^2 := by nlinarith only [mul_nonneg hW0 (sub_nonneg.mpr hW)]
  have hA' : A ≤ B*W^2/U^2 := (le_div_iff₀ (sq_pos_of_pos hU)).2 hA
  have hOm : |O| ≤ B^2*W^2/U^2 := by
    calc
      _ ≤ B*A := hO
      _ ≤ B*(B*W^2/U^2) := by gcongr
      _ = _ := by ring
  have hDOm : |dO| ≤ B^2*(eps/theta)/U^2*W^2*T := by
    calc
      _ ≤ B*(eps/theta)*A*T := hdO
      _ ≤ B*(eps/theta)*(B*W^2/U^2)*T := by gcongr
      _ = _ := by ring
  have h1e : |1-eps| ≤ 1 := abs_le.mpr ⟨by linarith only [he1],by linarith only [he]⟩
  have h2e : |eps*(2-eps)| ≤ 2*eps := by
    rw [abs_of_nonneg (mul_nonneg he (by linarith only [he1]))]
    nlinarith only [sq_nonneg eps]
  have hsum :
      |-(ydu*pvE+du*puvE+(1-eps)*(y*a+pu*au)-
          eps*(2-eps)*(yv*pv+pu*puv))+k*(dO*luE+O*dlu)| ≤
      |ydu| *|pvE|+|du| *|puvE|+
        |1-eps| *(|y| *|a|+|pu| *|au|)+
        |eps*(2-eps)| *(|yv| *|pv|+|pu| *|puv|)+
        |k| *(|dO| *|luE|+|O| *|dlu|) := by
    have h1 := abs_add_le (ydu*pvE) (du*puvE)
    have h2 := abs_add_le (ydu*pvE+du*puvE) ((1-eps)*(y*a+pu*au))
    have h3 := abs_sub (ydu*pvE+du*puvE+(1-eps)*(y*a+pu*au))
      (eps*(2-eps)*(yv*pv+pu*puv))
    have h4 := abs_add_le (-(ydu*pvE+du*puvE+(1-eps)*(y*a+pu*au)-
      eps*(2-eps)*(yv*pv+pu*puv))) (k*(dO*luE+O*dlu))
    have h5 := abs_add_le (y*a) (pu*au)
    have h6 := abs_add_le (yv*pv) (pu*puv)
    have h7 := abs_add_le (dO*luE) (O*dlu)
    simp only [abs_mul,abs_neg] at h1 h2 h3 h4 h5 h6 h7
    have h5' := mul_le_mul_of_nonneg_left h5 (abs_nonneg (1-eps))
    have h6' := mul_le_mul_of_nonneg_left h6 (abs_nonneg (eps*(2-eps)))
    have h7' := mul_le_mul_of_nonneg_left h7 (abs_nonneg k)
    simp only [abs_mul] at h6' ⊢
    linarith only [h1,h2,h3,h4,h5',h6',h7']
  calc
    _ ≤ |ydu| *|pvE|+|du| *|puvE|+
        |1-eps| *(|y| *|a|+|pu| *|au|)+
        |eps*(2-eps)| *(|yv| *|pv|+|pu| *|puv|)+
        |k| *(|dO| *|luE|+|O| *|dlu|) := hsum
    _ ≤ (B*(eps/theta)/U^2*W*T)*(B/U*W)+(B*eps)*(B/U^2*W)+
        1*((B/U^2*W)*(B*(eps/theta)/U*W*T)+(B/U)*(B*(eps/theta)/U^2*W*T))+
        (2*eps)*((B/U^2*W)*(B/U*W)+(B/U)*(B/U^2*W))+
        B*((B^2*(eps/theta)/U^2*W^2*T)*(B/U)+(B^2*W^2/U^2)*(B*eps/U)) := by gcongr
    _ = B^2*(eps/theta)/U^3*W^2*T+B^2*eps/U^2*W+
        B^2*(eps/theta)/U^3*W^2*T+B^2*(eps/theta)/U^3*W*T+
        2*B^2*eps/U^3*W^2+2*B^2*eps/U^3*W+
        B^4*(eps/theta)/U^3*W^2*T+B^4*eps/U^3*W^2 := by ring
    _ ≤ B^2*(eps/theta)/U^3*W^2*T+B^2*(eps/theta)/U^3*W^2*T+
        B^2*(eps/theta)/U^3*W^2*T+B^2*(eps/theta)/U^3*W^2*T+
        2*B^2*(eps/theta)/U^3*W^2*T+2*B^2*(eps/theta)/U^3*W^2*T+
        B^4*(eps/theta)/U^3*W^2*T+B^4*(eps/theta)/U^3*W^2*T := by
      have hUT : U ≤ T := hU1.trans hT
      have hscale : B^2*eps/U^2*W ≤ B^2*(eps/theta)/U^3*W^2*T := by
        calc
          _ = B^2*eps/U^3*W*U := by field_simp
          _ ≤ B^2*(eps/theta)/U^3*W^2*T := by gcongr
      have hrest : 2*B^2*eps/U^3*W^2 ≤ 2*B^2*(eps/theta)/U^3*W^2*T := by
        calc
          _ = 2*B^2*eps/U^3*W^2*1 := by ring
          _ ≤ _ := by gcongr
      have hrest' : 2*B^2*eps/U^3*W ≤ 2*B^2*(eps/theta)/U^3*W^2*T := by
        calc
          _ = 2*B^2*eps/U^3*W*1 := by ring
          _ ≤ _ := by gcongr
      have hlast : B^4*eps/U^3*W^2 ≤ B^4*(eps/theta)/U^3*W^2*T := by
        calc
          _ = B^4*eps/U^3*W^2*1 := by ring
          _ ≤ _ := by gcongr
      linarith only [hscale,hrest,hrest',hlast,
        mul_le_mul_of_nonneg_right hW2 (show 0 ≤ B^2*(eps/theta)/U^3*T by positivity)]
    _ = _ := by ring

end CriticalCollapse.RiEps
