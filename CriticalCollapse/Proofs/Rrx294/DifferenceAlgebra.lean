module

public import CriticalCollapse.Proofs.Rrx294.Parameters

@[expose] public section
namespace CriticalCollapse.Rrx294

/-- Graph node RR-65-6: the thin-strip
remainder has the reviewed epsilon square-root width, with no extra epsilon gain. -/
theorem rr656_thinStripRemainder {width eps U C : ℝ} (hw : 0 ≤ width)
    (he : Real.sqrt width ≤ eps) (hC : 0 ≤ C) (hU : 0 < U) :
    C * width * U ^ (-(20 : ℝ)) ≤
      C * eps * Real.sqrt width * U ^ (-(20 : ℝ)) := by
  have hs : 0 ≤ Real.sqrt width := Real.sqrt_nonneg _
  have hh := mul_le_mul_of_nonneg_right he hs
  rw [Real.mul_self_sqrt hw] at hh
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hC)
    (Real.rpow_nonneg hU.le (-(20 : ℝ)))

/-- Graph node RR-65-7: Case A absorbs
the corrected strip remainder into the desired zero-edge power. -/
theorem rr657_caseA {U width eps k eta K : ℝ} (hU : 0 < U) (he : 0 ≤ eps)
    (hcase : Real.sqrt width ≤ U ^ (K - k - eta)) :
    eps * Real.sqrt width * U ^ (-K) ≤ eps * U ^ (-k - eta) := by
  calc
    _ ≤ eps * U ^ (K - k - eta) * U ^ (-K) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcase he)
        (Real.rpow_nonneg hU.le _)
    _ = _ := by
      rw [mul_assoc, ← Real.rpow_add hU]
      congr 2
      ring

/-- Graph node RR-65-7: Case B uses
the crude absolute bound and the epsilon-small positive loss power. -/
theorem rr657_caseB {U eps k eta C value : ℝ} (hU : 0 < U)
    (hbound : |value| ≤ C * U ^ (-k)) (hsmall : C * U ^ eta ≤ eps) :
    |value| ≤ eps * U ^ (-k - eta) := by
  calc
    |value| ≤ C * U ^ (-k) := hbound
    _ = (C * U ^ eta) * U ^ (-k - eta) := by
      rw [mul_assoc, ← Real.rpow_add hU]
      congr 1
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hsmall (Real.rpow_nonneg hU.le _)

/-- Graph node RR-65-7: the complete
pointwise case-split algebra for each of the four k-families. The geometric
small-width implication is kept explicit in this intermediate lemma. -/
theorem rr657_caseSplit {U width eps k eta K C D E value : ℝ}
    (hU : 0 < U) (he : 0 ≤ eps) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hstrip : |value| ≤ C * eps * U ^ (-k - eta) +
      D * eps * Real.sqrt width * U ^ (-K))
    (hcrude : |value| ≤ E * U ^ (-k))
    (hsmall : U ^ (K - k - eta) < Real.sqrt width → E * U ^ eta ≤ eps) :
    |value| ≤ (C + D + 1) * eps * U ^ (-k - eta) := by
  have hp : 0 ≤ eps * U ^ (-k - eta) := mul_nonneg he (Real.rpow_nonneg hU.le _)
  by_cases hc : Real.sqrt width ≤ U ^ (K - k - eta)
  · have hh := mul_le_mul_of_nonneg_left (rr657_caseA hU he hc) hD
    nlinarith
  · have hh := rr657_caseB hU hcrude (hsmall (lt_of_not_ge hc))
    nlinarith

end CriticalCollapse.Rrx294
