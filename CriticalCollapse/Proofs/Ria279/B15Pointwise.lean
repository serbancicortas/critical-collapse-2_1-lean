module

public import CriticalCollapse.Proofs.Rij276.LapseIdentity
public import CriticalCollapse.Proofs.Ria279.FifthGeometry

@[expose] public section
namespace CriticalCollapse.Ria279

/-- Graph node RIB-B15, Step 1 (RI-GAPS-B L129–133): algebra of
the lapse-wave difference using both improved first scalar weights. -/
theorem ribB15_pointwise {U V d Λ C A B R a b gu gv Ω Q : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hR : 0 ≤ R)
    (_hC : 0 ≤ C) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : |a| ≤ A*R^2*(U^(d-1/2)*V^(-d-1/2)))
    (hb : |b| ≤ B*R*(U^(d-1/2)*V^(-d-1/2))*V)
    (hgu : |gu| ≤ U⁻¹) (hgv : |gv| ≤ (U*V)^(-(1:ℝ)/2))
    (hΩ0 : 0 ≤ Ω) (hΩ : Ω ≤ C*(U/V)^d)
    (hQ : Q = -(gu*a+b*gv+a*b)+(Λ/2)*Ω) :
    |Q| ≤ B*R*U^(d-1)*V^(-d) +
      A*R^2*U^(d-3/2)*V^(-d-1/2) +
      A*B*R^3*(U^(d-1/2)*V^(-d-1/2))^2*V + (|Λ|/2)*C*(U/V)^d := by
  have h1 : |gu*a| ≤ A*R^2*U^(d-3/2)*V^(-d-1/2) := by
    rw [abs_mul]
    calc
      _ ≤ U⁻¹*(A*R^2*(U^(d-1/2)*V^(-d-1/2))) :=
        mul_le_mul hgu ha (abs_nonneg _) (inv_nonneg.mpr hU.le)
      _ = _ := by
        rw [← Real.rpow_neg_one U]
        calc
          _ = A*R^2*(U^(-1:ℝ)*U^(d-1/2))*V^(-d-1/2) := by ring
          _ = _ := by rw [← Real.rpow_add hU]; congr 3; ring
  have h2 : |b*gv| ≤ B*R*U^(d-1)*V^(-d) := by
    rw [abs_mul]
    calc
      _ ≤ (B*R*(U^(d-1/2)*V^(-d-1/2))*V)*(U*V)^(-(1:ℝ)/2) :=
        mul_le_mul hb hgv (abs_nonneg _) (by positivity)
      _ = _ := by
        rw [Real.mul_rpow hU.le hV.le]
        have hu : U^(d-1/2)*U^(-(1:ℝ)/2) = U^(d-1) := by
          rw [← Real.rpow_add hU]; congr 1; ring
        have hv : V^(-d-1/2)*V*V^(-(1:ℝ)/2) = V^(-d) := by
          calc
            _ = V^(-d-1/2)*V^(1:ℝ)*V^(-(1:ℝ)/2) := by rw [Real.rpow_one]
            _ = _ := by rw [← Real.rpow_add hV,← Real.rpow_add hV]; congr 1; ring
        calc
          _ = B*R*(U^(d-1/2)*U^(-(1:ℝ)/2))*(V^(-d-1/2)*V*V^(-(1:ℝ)/2)) := by ring
          _ = _ := by rw [hu,hv]
  have h3 : |a*b| ≤ A*B*R^3*(U^(d-1/2)*V^(-d-1/2))^2*V := by
    rw [abs_mul]
    convert mul_le_mul ha hb (abs_nonneg _) (by positivity : 0 ≤ A*R^2*(U^(d-1/2)*V^(-d-1/2))) using 1; ring
  have h4 : |(Λ/2)*Ω| ≤ (|Λ|/2)*C*(U/V)^d := by
    rw [abs_mul,abs_div,abs_of_nonneg hΩ0]
    rw [abs_of_pos (by norm_num : (0:ℝ)<2)]
    convert mul_le_mul_of_nonneg_left hΩ (show 0 ≤ |Λ|/2 by positivity) using 1; ring
  rw [hQ]
  have hh := abs_add_le (-(gu*a+b*gv+a*b)) ((Λ/2)*Ω)
  rw [abs_neg] at hh
  have hi := abs_add_le (gu*a+b*gv) (a*b)
  have hj := abs_add_le (gu*a) (b*gv)
  linarith only [hh,hi,hj,h1,h2,h3,h4]

end CriticalCollapse.Ria279
