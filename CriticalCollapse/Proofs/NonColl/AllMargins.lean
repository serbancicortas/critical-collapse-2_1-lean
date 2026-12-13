module

public import CriticalCollapse.Proofs.NonColl.PowerIntegrability
public import CriticalCollapse.Proofs.NonColl.LowRows

@[expose] public section

namespace CriticalCollapse.NonColl

open Set MeasureTheory RiiX2

/-- Graph node L94-MARGINS (L1294-CLOSE §3–4; §2–4):
for every real m≥2, all preliminary, four J, two flux and thirteen bulk
exponent margins hold, with slack at least (4m-1)/(16m²)>0. The source
power integrals converge; the two changing-case rows and the logarithmic
J term satisfy the landed L94-K bounds with constants before cutoffs.
The six other A1 rows exceed the forcing scale, and the actual-energy
Young absorption is retained. The statement is the direct conjunction
of these source clauses; no integer-n contract is applied at real m. -/
theorem l94Margins {m : ℝ} (hm : 2 ≤ m) :
    let t := 1 / (2 * m)
    (0 < l94Beta t ∧ 0 < l94Mu t ∧
    0 < l94Q t + 1 + l94Beta t - 2 ∧
    0 < (l94Q t + 1) / 2 - l94Beta t ∧
    0 < 1 + l94Delta2 t / 2 - l94Beta t ∧
    0 < (l94Delta1 t + l94Beta t) / 2 - l94Beta t ∧
    0 < (l94Delta1 t + l94Delta2 t + 3 - l94Q t - l94Alpha t) / 2 -
      l94Beta t ∧
    0 < (2 + 2 * t - t ^ 2) - l94Delta1 t ∧
    0 < (3 + l94Q t - 2 * l94Alpha t) - l94Delta2 t ∧
    0 < l94Beta t / 2) ∧
    (0 < (4 * m - 1) / (16 * m ^ 2) ∧
      ∀ i : Fin 13, (4 * m - 1) / (16 * m ^ 2) ≤
        l94BulkExponent t i - l94BulkTarget t i) ∧
    (∀ i : Fin 7, i.val ≠ 2 →
      2 + 2 * t - t ^ 2 < l94BulkExponent t ⟨i.val, by omega⟩) ∧
    (let q := l94Q t
    let a := l94Alpha t
    let b := l94Beta t
    0 < q ∧ q < 1 ∧ 1 < a ∧ a < 2 ∧
    -1 < (q - 1) / 2 ∧ -1 - q < -1 ∧
    0 < q + 2 ∧
    3 - 2 * a - q < 0 ∧ q - 1 < 0 ∧ 1 - a < 0 ∧
    0 < 5 + q - a ∧ 0 < b + q - 1 ∧ 0 < q + 3 - a ∧
    0 < (q + 1) ^ 2 ∧
    1 - 2 * a < -1 ∧ q - 2 * a < -1 ∧
    0 < 4 + 2 * q - a ∧ 0 < (3 * q + 5 - 2 * a) / 2 ∧
    0 < 2 * q + 1 ∧ 0 < q + 7 - 2 * a ∧
    0 < 2 * q + 6 - 2 * a ∧ 0 < 3 * q ∧ 0 < 3 * q + 1 ∧
    0 < q + 3 - a ∧
    0 < 3 - 2 * a + (3 - t) * (1 - t) ∧
    0 < q + 2 - a) ∧
    ((∀ (i : Fin 17) (X : ℝ),
      IntervalIntegrable (fun y : ℝ => y ^ l94OuterExponent t i) volume 0 X) ∧
    (∀ (e A X : ℝ), 0 < A → A ≤ X →
      IntervalIntegrable (fun x : ℝ => x ^ e) volume A X)) ∧
    (∀ C0 > 0, ∀ c0 > 0,
      (let t := 1 / (2 * m)
    ∃ C : ℝ, 0 < C ∧ ∀ X Y Z A : ℝ,
      IsPowerTriangle (l94Beta t) C0 c0 X Y Z A →
      IntervalIntegrable
        (fun y => y ^ (2 * m - 2) *
          (∫ x in powerCurve A (l94Beta t) y..X, x ^ (2 - 2 * l94Alpha t)))
        volume Y Z ∧
      (∫ y in Y..Z, y ^ (2 * m - 2) *
        (∫ x in powerCurve A (l94Beta t) y..X, x ^ (2 - 2 * l94Alpha t))) ≤
        C * X ^ (2 + (4 * m - 1) / (4 * m ^ 2))) ∧
      (let t := 1 / (2 * m)
    ∃ C : ℝ, 0 < C ∧ ∀ X Y Z A : ℝ,
      IsPowerTriangle (l94Beta t) C0 c0 X Y Z A →
      IntervalIntegrable
        (fun y => y ^ (m - 1) * Real.sqrt
          (∫ x in powerCurve A (l94Beta t) y..X,
            x ^ (l94Q t + 1 - 2 * l94Alpha t))) volume Y Z ∧
      (∫ y in Y..Z, y ^ (m - 1) * Real.sqrt
        (∫ x in powerCurve A (l94Beta t) y..X,
          x ^ (l94Q t + 1 - 2 * l94Alpha t))) ≤
        C * X ^ (l94Q t + 2 - l94Alpha t)) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ X Y Z A : ℝ,
      IsPowerTriangle (l94Beta t) C0 c0 X Y Z A →
      IntervalIntegrable
        (fun y => ∫ x in powerCurve A (l94Beta t) y..X, x ^ (-1 : ℝ)) volume Y Z ∧
      (∫ y in Y..Z, ∫ x in powerCurve A (l94Beta t) y..X, x ^ (-1 : ℝ)) ≤
        C * X ^ l94Beta t)) ∧
    (∀ E A B : ℝ, 0 ≤ E → E ≤ A + B * Real.sqrt E → E ≤ 2 * A + B ^ 2) := by
  dsimp only
  have hp := l94Margins_parameter hm
  refine ⟨l94Margins_preliminaryJFlux hp.1 hp.2, ?_,
    l94Margins_strongerA1 hp.1 hp.2, l94Margins_integrability hp.1 hp.2,
    l94Margins_powerIntegrability hp.1 hp.2, ?_, ?_⟩
  · have hr := l94Margins_realM hm
    exact hr.2.2.2.2.2
  · intro C0 hC0 c0 hc0
    exact ⟨l94Margins_row3 hm hC0 hc0, l94Margins_row9 hm hC0 hc0,
      l94Margins_logIntegral hp.1 hp.2 hC0 hc0⟩
  · intro E A B hE h
    exact l94Margins_absorb hE h

end CriticalCollapse.NonColl
