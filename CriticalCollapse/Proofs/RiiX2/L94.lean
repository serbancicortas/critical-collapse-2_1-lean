module

public import CriticalCollapse.Proofs.RiiX2.IntegralBounds

@[expose] public section

namespace CriticalCollapse.RiiX2

open Set MeasureTheory

/-- The two-dimensional Region-II terminal triangle in positive magnitudes,
L1294-CLOSE §4 L.110–112: y=|V'| ranges from Y=|V| to Z=|V_C(u)|,
and x=|u'| ranges from A*y^(1/β)=|u_C(V')| to X=|u|.
The bound A≥c0 records precisely the source curve lower estimate. -/
def IsPowerTriangle (β C0 c0 X Y Z A : ℝ) : Prop :=
  0 < X ∧ 0 < Y ∧ Y ≤ Z ∧ Z ≤ C0 * X ^ β ∧ c0 ≤ A ∧
    ∀ y ∈ Icc Y Z, powerCurve A β y ≤ X

/-- Graph node L94-K (L1294-CLOSE §4 L.113–120): a single power theorem
covers the double integral (ρ=1) and the square-root integral (ρ=1/2).
The constant precedes every point, cutoff, and exact curve coefficient. -/
theorem l94K {β b e ρ C0 c0 : ℝ}
    (hβ : 0 < β) (hb : -1 < b) (hρ : 0 < ρ) (hC : 0 < C0) (hc : 0 < c0)
    (hE : 0 < (e + 1) * ρ + β * (b + 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ X Y Z A : ℝ, IsPowerTriangle β C0 c0 X Y Z A →
      IntervalIntegrable
        (fun y => y ^ b * (∫ x in powerCurve A β y..X, x ^ e) ^ ρ) volume Y Z ∧
      (∫ y in Y..Z, y ^ b * (∫ x in powerCurve A β y..X, x ^ e) ^ ρ) ≤
        C * X ^ ((e + 1) * ρ + β * (b + 1)) := by
  obtain ⟨C, hCpos, hbound⟩ := l94K_outerBound hβ hb hρ hC hc hE
  refine ⟨C, hCpos, ?_⟩
  intro X Y Z A hT
  have hlo : ContinuousOn (powerCurve A β) (Icc Y Z) := by
    apply continuousOn_const.mul
    exact continuousOn_id.rpow_const
      (fun y hy => Or.inl (ne_of_gt (hT.2.1.trans_le hy.1)))
  apply hbound X Y Z (powerCurve A β) hT.1 hT.2.1 hT.2.2.1 hT.2.2.2.1 hlo
  intro y hy
  refine ⟨?_, hT.2.2.2.2.2 y hy⟩
  exact mul_le_mul_of_nonneg_right hT.2.2.2.2.1
    (Real.rpow_nonneg (hT.2.1.le.trans hy.1) _)

/-- Graph node L94-K(i) (L1294-CLOSE §4 L.114–115): the integrated
negative-power bound with E=e+1+β(b+1)>0, including e=-1 with no log loss.
Integrability of the displayed iterated integral is part of the conclusion. -/
theorem l94K_doubleIntegral {β b e C0 c0 : ℝ}
    (hβ : 0 < β) (hb : -1 < b) (hC : 0 < C0) (hc : 0 < c0)
    (hE : 0 < e + 1 + β * (b + 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ X Y Z A : ℝ, IsPowerTriangle β C0 c0 X Y Z A →
      IntervalIntegrable
        (fun y => y ^ b * (∫ x in powerCurve A β y..X, x ^ e)) volume Y Z ∧
      (∫ y in Y..Z, y ^ b * (∫ x in powerCurve A β y..X, x ^ e)) ≤
        C * X ^ (e + 1 + β * (b + 1)) := by
  simpa only [mul_one, Real.rpow_one] using
    l94K (ρ := 1) hβ hb (by norm_num) hC hc (by simpa using hE)

/-- Graph node L94-K(ii) (L1294-CLOSE §4 L.115–120): the square-root
integrated negative-power bound with E'=(e+1)/2+β(b+1)>0, including e=-1
without a logarithmic loss in the final X power. -/
theorem l94K_sqrtIntegral {β b e C0 c0 : ℝ}
    (hβ : 0 < β) (hb : -1 < b) (hC : 0 < C0) (hc : 0 < c0)
    (hE : 0 < (e + 1) / 2 + β * (b + 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ X Y Z A : ℝ, IsPowerTriangle β C0 c0 X Y Z A →
      IntervalIntegrable
        (fun y => y ^ b * Real.sqrt (∫ x in powerCurve A β y..X, x ^ e)) volume Y Z ∧
      (∫ y in Y..Z, y ^ b * Real.sqrt (∫ x in powerCurve A β y..X, x ^ e)) ≤
        C * X ^ ((e + 1) / 2 + β * (b + 1)) := by
  simpa only [Real.sqrt_eq_rpow, div_eq_mul_inv, one_mul] using
    l94K (ρ := 1 / 2) hβ hb (by norm_num) hC hc (by simpa [div_eq_mul_inv] using hE)

end CriticalCollapse.RiiX2
