module

public import CriticalCollapse.Proofs.Rrx294.Parameters

@[expose] public section
namespace CriticalCollapse.RrChainE

/-- Graph node RR-F1-RI, use I-4 (RR-F1-DOWNSTREAM §2.1 step 3,
§2.2): the second exponential-lapse derivative retains h2, 2 h1 ell,
and h1 squared. Its total anomaly is linear in epsilon after the source
weight comparisons Q L<=R and Q squared<=R. -/
theorem rrF1RI_lapseCrossTerms {h1 h2 ell A B eps Q R L : ℝ}
    (hA : 0 ≤ A) (he0 : 0 ≤ eps) (he1 : eps ≤ 1) (hQ : 0 ≤ Q)
    (h1bound : |h1| ≤ A*eps*Q) (h2bound : |h2| ≤ B*eps*R) (hl : |ell| ≤ L)
    (hQL : Q*L ≤ R) (hQ2 : Q^2 ≤ R) :
    |h2 + 2*h1*ell + h1^2| ≤ (B+2*A+A^2)*eps*R := by
  have hL : 0 ≤ L := (abs_nonneg ell).trans hl
  have hR : 0 ≤ R := (sq_nonneg Q).trans hQ2
  have he2 : eps^2 ≤ eps := by nlinarith
  have hcross : |h1*ell| ≤ A*eps*R := by
    rw [abs_mul]
    calc
      _ ≤ (A*eps*Q)*L := mul_le_mul h1bound hl (abs_nonneg _) (by positivity)
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hQL (mul_nonneg hA he0)]
  have hquad : h1^2 ≤ A^2*eps*R := by
    calc
      h1^2 = |h1|^2 := (sq_abs _).symm
      _ ≤ (A*eps*Q)^2 := pow_le_pow_left₀ (abs_nonneg _) h1bound 2
      _ = A^2*eps^2*Q^2 := by ring
      _ ≤ A^2*eps*R := by gcongr
  have htri : |h2+2*h1*ell+h1^2| ≤ |h2|+|2*h1*ell|+|h1^2| := by
    have ht1 := abs_add_le (h2+2*h1*ell) (h1^2)
    have ht2 := abs_add_le h2 (2*h1*ell)
    linarith
  have habs : |2*h1*ell| = 2*|h1*ell| := by
    rw [mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [habs, abs_of_nonneg (sq_nonneg h1)] at htri
  nlinarith only [htri, h2bound, hcross, hquad]

/-- Graph node RR-F1-RI, use I-2 (RR-F1-DOWNSTREAM §2.2): both
radius cross terms are retained. The common majorant factors are source
weight comparisons, rather than an assumed final consumer estimate. -/
theorem rrF1RI_radiusCrossTerms {rv rvv h1 h2 eps A B D E W : ℝ}
    (hrv : |rv| ≤ D) (hrvv : |rvv| ≤ E)
    (hh1 : |h1| ≤ A*eps*W) (hh2 : |h2| ≤ B*eps*W) :
    |rv*h2 + rvv*h1| ≤ (D*B+E*A)*eps*W := by
  have hD : 0 ≤ D := (abs_nonneg _).trans hrv
  have hE : 0 ≤ E := (abs_nonneg _).trans hrvv
  have hBW : 0 ≤ B*eps*W := (abs_nonneg _).trans hh2
  have hAW : 0 ≤ A*eps*W := (abs_nonneg _).trans hh1
  calc
    _ ≤ |rv*h2| + |rvv*h1| := abs_add_le _ _
    _ = |rv| * |h2| + |rvv| * |h1| := by rw [abs_mul, abs_mul]
    _ ≤ D*(B*eps*W) + E*(A*eps*W) := by gcongr
    _ = _ := by ring

end CriticalCollapse.RrChainE
