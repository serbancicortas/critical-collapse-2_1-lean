module

public import CriticalCollapse.Proofs.NonColl.Margins
public import CriticalCollapse.Proofs.RiiX2.L94

@[expose] public section

namespace CriticalCollapse.NonColl

open Set MeasureTheory RiiX2

/-- Graph node L94-MARGINS (L1294-CLOSE §3.2, J's A1 linear term):
the inner x^(-1) logarithm is integrable over the outer curve triangle
with final power β and no logarithmic loss in X. -/
theorem l94Margins_logIntegral {t C0 c0 : ℝ} (ht : 0 < t) (ht4 : t ≤ 1 / 4)
    (hC0 : 0 < C0) (hc0 : 0 < c0) :
    ∃ C : ℝ, 0 < C ∧ ∀ X Y Z A : ℝ,
      IsPowerTriangle (l94Beta t) C0 c0 X Y Z A →
      IntervalIntegrable
        (fun y => ∫ x in powerCurve A (l94Beta t) y..X, x ^ (-1 : ℝ)) volume Y Z ∧
      (∫ y in Y..Z, ∫ x in powerCurve A (l94Beta t) y..X, x ^ (-1 : ℝ)) ≤
        C * X ^ l94Beta t := by
  have hβ := (l94Margins_preliminaryJFlux ht ht4).1
  simpa only [Real.rpow_zero, zero_add, neg_add_cancel, mul_one, one_mul] using
    l94K_doubleIntegral (β := l94Beta t) (b := 0) (e := -1)
      hβ (by norm_num) hC0 hc0 (by simpa using hβ)

/-- Graph node L94-MARGINS (L1294-CLOSE §4, row 3 application): the
forcing integral has the same power at every real m≥2, including e=-1
and e>-1. The constant is chosen before all triangle sizes and cutoffs. -/
theorem l94Margins_row3 {m C0 c0 : ℝ} (hm : 2 ≤ m)
    (hC0 : 0 < C0) (hc0 : 0 < c0) :
    let t := 1 / (2 * m)
    ∃ C : ℝ, 0 < C ∧ ∀ X Y Z A : ℝ,
      IsPowerTriangle (l94Beta t) C0 c0 X Y Z A →
      IntervalIntegrable
        (fun y => y ^ (2 * m - 2) *
          (∫ x in powerCurve A (l94Beta t) y..X, x ^ (2 - 2 * l94Alpha t)))
        volume Y Z ∧
      (∫ y in Y..Z, y ^ (2 * m - 2) *
        (∫ x in powerCurve A (l94Beta t) y..X, x ^ (2 - 2 * l94Alpha t))) ≤
        C * X ^ (2 + (4 * m - 1) / (4 * m ^ 2)) := by
  dsimp only
  have hm0 : m ≠ 0 := by linarith
  have hp := l94Margins_parameter hm
  have hβ := (l94Margins_preliminaryJFlux hp.1 hp.2).1
  have hE : 2 - 2 * l94Alpha (1 / (2 * m)) + 1 +
      l94Beta (1 / (2 * m)) * (2 * m - 2 + 1) =
      2 + (4 * m - 1) / (4 * m ^ 2) := by
    dsimp [l94Alpha, l94Beta, l94Q]
    field_simp
    ring
  have hEpos : 0 < 2 + (4 * m - 1) / (4 * m ^ 2) := by
    have : 0 < (4 * m - 1) / (4 * m ^ 2) :=
      div_pos (by linarith) (mul_pos (by norm_num) (sq_pos_of_ne_zero hm0))
    linarith
  obtain ⟨C, hC, hbound⟩ := l94K_doubleIntegral hβ
    (b := 2 * m - 2) (e := 2 - 2 * l94Alpha (1 / (2 * m)))
    (by linarith) hC0 hc0 (by rw [hE]; exact hEpos)
  exact ⟨C, hC, fun X Y Z A hT => by simpa only [hE] using hbound X Y Z A hT⟩

/-- Graph node L94-MARGINS (L1294-CLOSE §4, row 9 application): the
square-root integral has power q+2-α at every real m≥2, including both
low-m transitions. Its constant precedes the triangle and its cutoffs. -/
theorem l94Margins_row9 {m C0 c0 : ℝ} (hm : 2 ≤ m)
    (hC0 : 0 < C0) (hc0 : 0 < c0) :
    let t := 1 / (2 * m)
    ∃ C : ℝ, 0 < C ∧ ∀ X Y Z A : ℝ,
      IsPowerTriangle (l94Beta t) C0 c0 X Y Z A →
      IntervalIntegrable
        (fun y => y ^ (m - 1) * Real.sqrt
          (∫ x in powerCurve A (l94Beta t) y..X,
            x ^ (l94Q t + 1 - 2 * l94Alpha t))) volume Y Z ∧
      (∫ y in Y..Z, y ^ (m - 1) * Real.sqrt
        (∫ x in powerCurve A (l94Beta t) y..X,
          x ^ (l94Q t + 1 - 2 * l94Alpha t))) ≤
        C * X ^ (l94Q t + 2 - l94Alpha t) := by
  dsimp only
  have hm0 : m ≠ 0 := by linarith
  have hp := l94Margins_parameter hm
  have hβ := (l94Margins_preliminaryJFlux hp.1 hp.2).1
  have hE : (l94Q (1 / (2 * m)) + 1 - 2 * l94Alpha (1 / (2 * m)) + 1) / 2 +
      l94Beta (1 / (2 * m)) * (m - 1 + 1) =
      l94Q (1 / (2 * m)) + 2 - l94Alpha (1 / (2 * m)) := by
    dsimp [l94Alpha, l94Beta, l94Q]
    field_simp
    ring
  have ht2 : (1 / (2 * m)) ^ 2 ≤ (1 / (2 * m)) / 4 := by nlinarith [hp.1, hp.2]
  have hEpos : 0 < l94Q (1 / (2 * m)) + 2 - l94Alpha (1 / (2 * m)) := by
    dsimp [l94Q, l94Alpha]
    nlinarith [hp.1, hp.2]
  obtain ⟨C, hC, hbound⟩ := l94K_sqrtIntegral hβ
    (b := m - 1) (e := l94Q (1 / (2 * m)) + 1 - 2 * l94Alpha (1 / (2 * m)))
    (by linarith) hC0 hc0 (by rw [hE]; exact hEpos)
  exact ⟨C, hC, fun X Y Z A hT => by simpa only [hE] using hbound X Y Z A hT⟩

end CriticalCollapse.NonColl
