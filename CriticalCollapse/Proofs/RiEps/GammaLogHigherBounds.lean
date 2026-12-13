module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.RiEps

/-- Graph node RIE-DU (RIEOPEN-CLOSE §4.3, Step 2): the mixed
logarithmic gamma source has the eps/theta/(UV) weight after the
registered radius/scale gains are applied to each product difference. -/
theorem gammaDifference_logMixed_algebra
    {B U V w Z T eps theta r rE p pE g ge gv gev dl k : ℝ}
    (hB : 0 ≤ B) (hU : 0 < U) (hU1 : U ≤ 1) (hV : 0 < V)
    (hw : 0 ≤ w) (hZ : 1 ≤ Z) (hT : 0 ≤ T) (hTZ : T ≤ Z)
    (he : 0 ≤ eps) (ht : 0 < theta) (ht1 : theta ≤ 1)
    (hrE : |rE| ≤ 3*r) (hk : |k| ≤ B)
    (hscale : r*U*w ≤ B) (hscaleV : U*V*w ≤ B) (hscaleR : r^2*w ≤ B)
    (hDL : |dl| ≤ B*(eps/theta)/(U*V)*T)
    (hDGv : |gev-gv| ≤ B*(eps/theta)*w/V*Z)
    (hDG : |ge-g| ≤ B*(eps/theta)*w*Z) (hpE : |pE| ≤ B)
    (hGv : |gv| ≤ B*w/V) (hG : |g| ≤ B*w)
    (hDR : |rE-r| ≤ B*eps*r^2*U)
    (hDP : |pE-p| ≤ B*eps*r^2*w*T) :
    |dl-k*(gev*rE+ge*pE-gv*r-g*p)| ≤
      (B+3*B^3+2*B^4+B^5)*(eps/theta)/(U*V)*Z := by
  have hDL' : |dl| ≤ B*(eps/theta)/(U*V)*Z := hDL.trans (by gcongr)
  have hr : 0 ≤ r := by linarith only [abs_nonneg rE,hrE]
  have hZ0 : 0 ≤ Z := le_trans (by norm_num) hZ
  have he' : eps ≤ eps/theta := (le_div_iff₀ ht).2
    (by nlinarith only [mul_nonneg he (sub_nonneg.mpr ht1)])
  have hU2 : U^2 ≤ 1 := by nlinarith only [hU,hU1]
  have h1 : |gev-gv| *|rE| ≤ 3*B^2*(eps/theta)/(U*V)*Z := by
    calc
      _ ≤ (B*(eps/theta)*w/V*Z)*(3*r) := by gcongr
      _ = (3*B*(eps/theta)/(U*V)*Z)*(r*U*w) := by field_simp
      _ ≤ (3*B*(eps/theta)/(U*V)*Z)*B := by gcongr
      _ = _ := by ring
  have h2 : |ge-g| *|pE| ≤ B^3*(eps/theta)/(U*V)*Z := by
    calc
      _ ≤ (B*(eps/theta)*w*Z)*B := by gcongr
      _ = (B^2*(eps/theta)/(U*V)*Z)*(U*V*w) := by field_simp
      _ ≤ (B^2*(eps/theta)/(U*V)*Z)*B := by gcongr
      _ = _ := by ring
  have h3 : |gv| *|rE-r| ≤ B^3*(eps/theta)/(U*V)*Z := by
    calc
      _ ≤ (B*w/V)*(B*eps*r^2*U) := by gcongr
      _ = B^2*eps/(U*V)*(r^2*w)*U^2 := by field_simp
      _ ≤ B^2*eps/(U*V)*B*1 := by gcongr
      _ = B^3*eps/(U*V)*1 := by ring
      _ ≤ _ := by gcongr
  have h4 : |g| *|pE-p| ≤ B^4*(eps/theta)/(U*V)*Z := by
    calc
      _ ≤ (B*w)*(B*eps*r^2*w*T) := by gcongr
      _ = B^2*eps/(U*V)*(r^2*w)*(U*V*w)*T := by field_simp
      _ ≤ B^2*(eps/theta)/(U*V)*B*B*Z := by gcongr
      _ = _ := by ring
  have hid : gev*rE+ge*pE-gv*r-g*p =
      (gev-gv)*rE+(ge-g)*pE+gv*(rE-r)+g*(pE-p) := by ring
  rw [hid]
  calc
    _ ≤ |dl|+|k| *(|gev-gv| *|rE|+|ge-g| *|pE|+|gv| *|rE-r|+|g| *|pE-p|) := by
      have h1 := abs_add_le ((gev-gv)*rE) ((ge-g)*pE)
      have h2 := abs_add_le ((gev-gv)*rE+(ge-g)*pE) (gv*(rE-r))
      have h3 := abs_add_le ((gev-gv)*rE+(ge-g)*pE+gv*(rE-r)) (g*(pE-p))
      have hh := abs_sub dl (k*((gev-gv)*rE+(ge-g)*pE+gv*(rE-r)+g*(pE-p)))
      simp only [abs_mul] at h1 h2 h3 hh
      exact hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (by linarith only [h1,h2,h3]) (abs_nonneg _)))
    _ ≤ B*(eps/theta)/(U*V)*Z+B*(3*B^2*(eps/theta)/(U*V)*Z+
        B^3*(eps/theta)/(U*V)*Z+B^3*(eps/theta)/(U*V)*Z+B^4*(eps/theta)/(U*V)*Z) := by gcongr
    _ = _ := by ring

/-- Graph node RIE-DU (RIEOPEN-CLOSE §4.3, Step 3): the pure
second-u logarithmic gamma source retains the improved first-u gamma
difference, and hence needs only a logarithm absorbed by J. -/
theorem gammaDifference_logSecondU_algebra
    {B U w ell J eps r rE q qE g ge gu geu dl k : ℝ}
    (hB : 0 ≤ B) (hU : 0 < U) (hU1 : U ≤ 1) (hw : 0 ≤ w)
    (hL : 1 ≤ ell) (hLJ : ell ≤ J) (he : 0 ≤ eps)
    (hr : 0 ≤ r) (hrU : r ≤ U) (hrE : |rE| ≤ 3*r)
    (hk : |k| ≤ B) (hscale : U^2*w ≤ B)
    (hDL : |dl| ≤ B*eps/U^2*J)
    (hDGu : |geu-gu| ≤ B*eps*w/U*ell)
    (hDG : |ge-g| ≤ B*eps*w*ell) (hqE : |qE| ≤ B)
    (hGu : |gu| ≤ B*w/U) (hG : |g| ≤ B*w)
    (hDR : |rE-r| ≤ B*eps*r^2*U)
    (hDQ : |qE-q| ≤ B*eps*r*U) :
    |dl-k*(geu*rE+ge*qE-gu*r-g*q)| ≤
      (B+3*B^3+3*B^4)*eps/U^2*J := by
  have hrEU : |rE| ≤ 3*U := hrE.trans (by gcongr)
  have hJ : 1 ≤ J := hL.trans hLJ
  have hL0 : 0 ≤ ell := le_trans (by norm_num) hL
  have hJ0 : 0 ≤ J := le_trans (by norm_num) hJ
  have hU2 : U^2 ≤ 1 := by nlinarith only [hU,hU1]
  have hr2 : r^2 ≤ U^2 := pow_le_pow_left₀ hr hrU 2
  have h1 : |geu-gu| *|rE| ≤ 3*B^2*eps/U^2*J := by
    calc
      _ ≤ (B*eps*w/U*ell)*(3*U) := by gcongr
      _ = (3*B*eps/U^2*ell)*(U^2*w) := by field_simp
      _ ≤ (3*B*eps/U^2*J)*B := by gcongr
      _ = _ := by ring
  have h2 : |ge-g| *|qE| ≤ B^3*eps/U^2*J := by
    calc
      _ ≤ (B*eps*w*ell)*B := by gcongr
      _ = (B^2*eps/U^2*ell)*(U^2*w) := by field_simp
      _ ≤ (B^2*eps/U^2*J)*B := by gcongr
      _ = _ := by ring
  have h3 : |gu| *|rE-r| ≤ B^3*eps/U^2*J := by
    calc
      _ ≤ (B*w/U)*(B*eps*r^2*U) := by gcongr
      _ = B^2*eps*(r^2*w) := by field_simp
      _ ≤ B^2*eps*(U^2*w) := by gcongr
      _ ≤ B^2*eps*B := by gcongr
      _ = B^3*eps/U^2*U^2 := by field_simp
      _ ≤ _ := by gcongr; exact hU2.trans hJ
  have h4 : |g| *|qE-q| ≤ B^3*eps/U^2*J := by
    calc
      _ ≤ (B*w)*(B*eps*r*U) := by gcongr
      _ ≤ (B*w)*(B*eps*U*U) := by gcongr
      _ = B^2*eps*(U^2*w) := by ring
      _ ≤ B^2*eps*B := by gcongr
      _ = B^3*eps/U^2*U^2 := by field_simp
      _ ≤ _ := by gcongr; exact hU2.trans hJ
  have hid : geu*rE+ge*qE-gu*r-g*q =
      (geu-gu)*rE+(ge-g)*qE+gu*(rE-r)+g*(qE-q) := by ring
  rw [hid]
  calc
    _ ≤ |dl|+|k| *(|geu-gu| *|rE|+|ge-g| *|qE|+|gu| *|rE-r|+|g| *|qE-q|) := by
      have h1 := abs_add_le ((geu-gu)*rE) ((ge-g)*qE)
      have h2 := abs_add_le ((geu-gu)*rE+(ge-g)*qE) (gu*(rE-r))
      have h3 := abs_add_le ((geu-gu)*rE+(ge-g)*qE+gu*(rE-r)) (g*(qE-q))
      have hh := abs_sub dl (k*((geu-gu)*rE+(ge-g)*qE+gu*(rE-r)+g*(qE-q)))
      simp only [abs_mul] at h1 h2 h3 hh
      exact hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (by linarith only [h1,h2,h3]) (abs_nonneg _)))
    _ ≤ B*eps/U^2*J+B*(3*B^2*eps/U^2*J+B^3*eps/U^2*J+B^3*eps/U^2*J+B^3*eps/U^2*J) := by gcongr
    _ = _ := by ring

end CriticalCollapse.RiEps
