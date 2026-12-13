module

public import CriticalCollapse.Proofs.Ria279.C2CrudeScalar

@[expose] public section
namespace CriticalCollapse.Ria279

/-- Graph node C2PHI-MAIN, E5 (C2PHI-I L299–334): the four
terms of the differentiated forcing have the exact r*T weight. P uses
the r*|u| form, while Q uses its r^2*X form. Here X=(U/V)^d and
G=(U*V)^(-1/2); the two weight comparisons follow from d≥3/4. -/
theorem c2phiMain_forcing_algebra {U V R X G C CP CQ P Q dP dQ gu gv guv gvv Fv : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hR : 0 ≤ R) (hRU : R ≤ U)
    (hX : 0 ≤ X) (hG : 0 ≤ G) (hC : 0 ≤ C) (hCP : 0 ≤ CP) (hCQ : 0 ≤ CQ)
    (hGV : G ≤ 1/V) (hUG : U*G ≤ X)
    (hP : |P| ≤ 2*C*R*U) (hQ : |Q| ≤ 2*C*R^2*X)
    (hdP : |dP| ≤ CP*R*X) (hdQ : |dQ| ≤ CQ*R*X*U/V)
    (hgu : |gu| ≤ 1/U) (hgv : |gv| ≤ G)
    (hguv : |guv| ≤ G/U) (hgvv : |gvv| ≤ G/V)
    (he : Fv = -dP*gv-P*gvv+dQ*gu+Q*guv) :
    |Fv| ≤ (CP+CQ+4*C)*R*X/V := by
  have h1 : |dP*gv| ≤ CP*R*X/V := by
    rw [abs_mul]
    calc
      _ ≤ (CP*R*X)*G := mul_le_mul hdP hgv (abs_nonneg _) (by positivity)
      _ ≤ (CP*R*X)*(1/V) := mul_le_mul_of_nonneg_left hGV (by positivity)
      _ = _ := by ring
  have h2 : |P*gvv| ≤ 2*C*R*X/V := by
    rw [abs_mul]
    calc
      _ ≤ (2*C*R*U)*(G/V) := mul_le_mul hP hgvv (abs_nonneg _) (by positivity)
      _ = (2*C*R/V)*(U*G) := by ring
      _ ≤ (2*C*R/V)*X := mul_le_mul_of_nonneg_left hUG (by positivity)
      _ = _ := by ring
  have h3 : |dQ*gu| ≤ CQ*R*X/V := by
    rw [abs_mul]
    calc
      _ ≤ (CQ*R*X*U/V)*(1/U) := mul_le_mul hdQ hgu (abs_nonneg _) (by positivity)
      _ = _ := by field_simp
  have h4 : |Q*guv| ≤ 2*C*R*X/V := by
    rw [abs_mul]
    have hRG : R*G ≤ U/V := by
      calc
        _ ≤ U*G := mul_le_mul_of_nonneg_right hRU hG
        _ ≤ U*(1/V) := mul_le_mul_of_nonneg_left hGV hU.le
        _ = _ := by ring
    calc
      _ ≤ (2*C*R^2*X)*(G/U) := mul_le_mul hQ hguv (abs_nonneg _) (by positivity)
      _ = (2*C*R*X/U)*(R*G) := by ring
      _ ≤ (2*C*R*X/U)*(U/V) := mul_le_mul_of_nonneg_left hRG (by positivity)
      _ = _ := by field_simp
  rw [he]
  have hh := abs_add_le (-dP*gv-P*gvv+dQ*gu) (Q*guv)
  have hi := abs_add_le (-dP*gv-P*gvv) (dQ*gu)
  have hj := abs_sub (-dP*gv) (P*gvv)
  simp only [neg_mul,abs_neg] at hj hh hi
  simp only [neg_mul]
  calc
    _ ≤ |dP*gv|+|P*gvv|+|dQ*gu|+|Q*guv| := by linarith only [hh,hi,hj]
    _ ≤ CP*R*X/V+2*C*R*X/V+CQ*R*X/V+2*C*R*X/V :=
      add_le_add (add_le_add (add_le_add h1 h2) h3) h4
    _ = _ := by ring

end CriticalCollapse.Ria279
