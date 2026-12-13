module

public import CriticalCollapse.Proofs.Ria279.F2Products

@[expose] public section
namespace CriticalCollapse.Ria279

/-- Graph node RIB-F2, Lemma P-F2 six-term estimate
(RI-GAPS-B L234–251): the non-improved P bound controls the third
background derivative term; the other five terms use the radius weight.
Here X=(U/V)^(c²), G=(U*V)^(-1/2), and U*G≤X follows from c²≥1/2. -/
theorem ribF2_sixTerms {U V R X G C CP CQ CP2 CQ2 P Q Pv Qv Pvv Qvv
    gu gv guv gvv guvv gvvv Fvv : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hR : 0 ≤ R) (hRU : R ≤ U)
    (hX : 0 ≤ X) (hG : 0 ≤ G) (hC : 0 ≤ C)
    (hCP : 0 ≤ CP) (hCQ : 0 ≤ CQ) (hCP2 : 0 ≤ CP2) (hCQ2 : 0 ≤ CQ2)
    (hGV : G ≤ 1/V) (hUG : U*G ≤ X)
    (hP : |P| ≤ 2*C*R*U) (hQ : |Q| ≤ 2*C*R^2*X)
    (hPv : |Pv| ≤ CP*R*X) (hQv : |Qv| ≤ CQ*R*X*U/V)
    (hPvv : |Pvv| ≤ CP2*X*U/V) (hQvv : |Qvv| ≤ CQ2*X*(U/V)^2)
    (hgu : |gu| ≤ 1/U) (hgv : |gv| ≤ G)
    (hguv : |guv| ≤ G/U) (hgvv : |gvv| ≤ G/V)
    (hguvv : |guvv| ≤ G/(U*V)) (hgvvv : |gvvv| ≤ G/V^2)
    (he : Fvv = -Pvv*gv-2*Pv*gvv-P*gvvv+Qvv*gu+2*Qv*guv+Q*guvv) :
    |Fvv| ≤ (CP2+2*CP+4*C+CQ2+2*CQ)*X*U/V^2 := by
  have hRG : R*G ≤ U/V := by
    calc
      _ ≤ U*G := mul_le_mul_of_nonneg_right hRU hG
      _ ≤ U*(1/V) := mul_le_mul_of_nonneg_left hGV hU.le
      _ = _ := by ring
  have hRGX : R*G ≤ X := (mul_le_mul_of_nonneg_right hRU hG).trans hUG
  have h1 : |Pvv*gv| ≤ CP2*X*U/V^2 := by
    rw [abs_mul]
    calc
      _ ≤ (CP2*X*U/V)*G := by gcongr
      _ ≤ (CP2*X*U/V)*(1/V) := by gcongr
      _ = _ := by ring
  have h2 : |Pv*gvv| ≤ CP*X*U/V^2 := by
    rw [abs_mul]
    calc
      _ ≤ (CP*R*X)*(G/V) := by gcongr
      _ = (CP*X/V)*(R*G) := by ring
      _ ≤ (CP*X/V)*(U/V) := by gcongr
      _ = _ := by ring
  have h3 : |P*gvvv| ≤ 2*C*X*U/V^2 := by
    rw [abs_mul]
    calc
      _ ≤ (2*C*R*U)*(G/V^2) := by gcongr
      _ = (2*C*U/V^2)*(R*G) := by ring
      _ ≤ (2*C*U/V^2)*X := by gcongr
      _ = _ := by ring
  have h4 : |Qvv*gu| ≤ CQ2*X*U/V^2 := by
    rw [abs_mul]
    calc
      _ ≤ (CQ2*X*(U/V)^2)*(1/U) := by gcongr
      _ = _ := by field_simp
  have h5 : |Qv*guv| ≤ CQ*X*U/V^2 := by
    rw [abs_mul]
    calc
      _ ≤ (CQ*R*X*U/V)*(G/U) := by gcongr
      _ = (CQ*X/V)*(R*G) := by field_simp
      _ ≤ (CQ*X/V)*(U/V) := by gcongr
      _ = _ := by ring
  have h6 : |Q*guvv| ≤ 2*C*X*U/V^2 := by
    rw [abs_mul]
    calc
      _ ≤ (2*C*R^2*X)*(G/(U*V)) := by gcongr
      _ = (2*C*R*X/(U*V))*(R*G) := by ring
      _ ≤ (2*C*U*X/(U*V))*(U/V) := by gcongr
      _ = _ := by field_simp
  rw [he]
  have hi : |-Pvv*gv-2*Pv*gvv-P*gvvv+Qvv*gu+2*Qv*guv+Q*guvv| ≤
      |Pvv*gv|+2*|Pv*gvv|+|P*gvvv|+|Qvv*gu|+2*|Qv*guv|+|Q*guvv| := by
    calc
      _ ≤ |-Pvv*gv-2*Pv*gvv-P*gvvv+Qvv*gu+2*Qv*guv|+|Q*guvv| := abs_add_le _ _
      _ ≤ (|-Pvv*gv-2*Pv*gvv-P*gvvv+Qvv*gu|+|2*Qv*guv|)+|Q*guvv| := by gcongr; exact abs_add_le _ _
      _ ≤ ((|-Pvv*gv-2*Pv*gvv-P*gvvv|+|Qvv*gu|)+|2*Qv*guv|)+|Q*guvv| := by gcongr; exact abs_add_le _ _
      _ ≤ (((|-Pvv*gv-2*Pv*gvv|+|P*gvvv|)+|Qvv*gu|)+|2*Qv*guv|)+|Q*guvv| := by gcongr; exact abs_sub _ _
      _ ≤ ((((|-Pvv*gv|+|2*Pv*gvv|)+|P*gvvv|)+|Qvv*gu|)+|2*Qv*guv|)+|Q*guvv| := by gcongr; exact abs_sub _ _
      _ = _ := by simp only [neg_mul,abs_neg,show (2:ℝ)*Pv*gvv = 2*(Pv*gvv) by ring,
          show (2:ℝ)*Qv*guv = 2*(Qv*guv) by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hm := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add h1
    (mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ)≤2))) h3) h4)
      (mul_le_mul_of_nonneg_left h5 (by norm_num : (0:ℝ)≤2))) h6
  exact hi.trans (by convert hm using 1; ring)

end CriticalCollapse.Ria279
