module

public import CriticalCollapse.Proofs.RiiX2.Curve
public import CriticalCollapse.Proofs.RiiX2.L94

@[expose] public section

namespace CriticalCollapse.RiiX2

open Set

/-- The real-m exponent β=(c²+2)/(2m), L1294-CLOSE §0 L.12 and §4 L.110. -/
noncomputable def realMBeta (q m : ℝ) : ℝ := (q + 2) / (2 * m)

/-- The positive coefficient of |V_C(u)|=K^(1/(2m))*|u|^β,
L1294-CLOSE §4 L.110. -/
noncomputable def vCurveCoefficient (L q m : ℝ) : ℝ := curveK L q ^ (1 / (2 * m))

/-- The exact positive inverse-curve coefficient, L1294-CLOSE §4 L.110:
|u_C(V)|=K^(-1/(q+2))*|V|^(1/β). -/
noncomputable def uCurveCoefficient (L q : ℝ) : ℝ := curveK L q ^ (-(1 / (q + 2)))

/-- The inverse real-m chart on v<0, L1294-CLOSE §0 L.13–14:
v=-|V|^(2m). -/
noncomputable def inverseVChart (m V : ℝ) : ℝ := -|V| ^ (2 * m)

/-- Graph node L94-K (§4 L.110): β is positive for all real m≥2;
this proof in fact only needs m>0 and q>0. -/
theorem realMBeta_pos {q m : ℝ} (hq : 0 < q) (hm : 0 < m) : 0 < realMBeta q m :=
  div_pos (by linarith) (mul_pos (by norm_num) hm)

/-- Graph node L94-K (L1294-CLOSE §0 L.12, identity I2): the real-m
parameter relation makes the geometric β equal the source value 2-α. -/
theorem realMBeta_identity {m : ℝ} (hm : m ≠ 0) :
    realMBeta (1 - 1 / (2 * m)) m = 2 - regionAlpha (1 - 1 / (2 * m)) := by
  unfold realMBeta regionAlpha
  field_simp
  ring

/-- Graph node L94-K (§4 L.110): the direct curve has exactly the
magnitude used by IsPowerTriangle, without an integer-m assumption. -/
theorem realM_curveMagnitude {L q m X : ℝ} (hL : 0 < L) (hX : 0 < X) :
    (curveK L q * X ^ (q + 2)) ^ (1 / (2 * m)) =
      vCurveCoefficient L q m * X ^ realMBeta q m := by
  rw [Real.mul_rpow (curveK_pos hL).le (Real.rpow_nonneg hX.le _), ← Real.rpow_mul hX.le]
  congr 2
  unfold realMBeta
  ring

/-- Graph node L94-K (§4 L.110–112): the exact inverse C-curve in the
real-m chart is the powerCurve used in the two integral theorems. -/
theorem realM_inverseCurve {L q m V : ℝ}
    (hL : 0 < L) (hq : 0 < q) (hm : 0 < m) (hV : V < 0) :
    |curveU L q (inverseVChart m V)| =
      powerCurve (uCurveCoefficient L q) (realMBeta q m) |V| := by
  have hK := curveK_pos (q := q) hL
  have hVabs : 0 < |V| := abs_pos.mpr (ne_of_lt hV)
  have hpower : 0 < |V| ^ (2 * m) := Real.rpow_pos_of_pos hVabs _
  have hb : 1 / realMBeta q m = 2 * m / (q + 2) := by
    unfold realMBeta
    field_simp
  unfold curveU inverseVChart powerCurve uCurveCoefficient
  simp only [abs_neg, abs_of_pos hpower]
  rw [abs_of_pos (Real.rpow_pos_of_pos (div_pos hpower hK) _),
    Real.div_rpow hpower.le hK.le, ← Real.rpow_mul hVabs.le,
    Real.rpow_neg hK.le, hb]
  rw [show 2 * m * (1 / (q + 2)) = 2 * m / (q + 2) by ring]
  ring

/-- Graph node L94-K (§4 L.110–112): the direct and inverse magnitude
curves are inverse, so the source upper x bound is automatic on the terminal
triangle. No restricted integer-n comparability theorem is used. -/
theorem realM_powerCurve_endpoint {L q m X : ℝ}
    (hL : 0 < L) (hq : 0 < q) (hm : 0 < m) (hX : 0 < X) :
    powerCurve (uCurveCoefficient L q) (realMBeta q m)
      (vCurveCoefficient L q m * X ^ realMBeta q m) = X := by
  have hK := curveK_pos (q := q) hL
  have hβ := realMBeta_pos hq hm
  have hb : (1 / (2 * m)) * (1 / realMBeta q m) = 1 / (q + 2) := by
    unfold realMBeta
    field_simp
  unfold powerCurve uCurveCoefficient vCurveCoefficient
  rw [Real.mul_rpow (Real.rpow_nonneg hK.le _) (Real.rpow_nonneg hX.le _),
    ← Real.rpow_mul hK.le, ← Real.rpow_mul hX.le, hb,
    show realMBeta q m * (1 / realMBeta q m) = 1 by field_simp,
    Real.rpow_one, ← mul_assoc, ← Real.rpow_add hK,
    neg_add_cancel, Real.rpow_zero, one_mul]

/-- Graph node L94-K (§4 L.110–112): each real-m terminal Region-II
triangle supplies the integral carrier's geometry with source constants.
Thus the proved integral bounds apply to the manuscript triangle itself. -/
theorem realM_isPowerTriangle {L q m X Y : ℝ}
    (hL : 0 < L) (hq : 0 < q) (hm : 0 < m) (hX : 0 < X) (hY : 0 < Y)
    (hYtop : Y ≤ vCurveCoefficient L q m * X ^ realMBeta q m) :
    IsPowerTriangle (realMBeta q m) (vCurveCoefficient L q m)
      (uCurveCoefficient L q) X Y
      (vCurveCoefficient L q m * X ^ realMBeta q m) (uCurveCoefficient L q) := by
  refine ⟨hX, hY, hYtop, le_rfl, le_rfl, ?_⟩
  intro y hy
  have hcoeff : 0 ≤ uCurveCoefficient L q :=
    Real.rpow_nonneg (curveK_pos hL).le _
  have hβ := realMBeta_pos hq hm
  calc
    powerCurve (uCurveCoefficient L q) (realMBeta q m) y ≤
        powerCurve (uCurveCoefficient L q) (realMBeta q m)
          (vCurveCoefficient L q m * X ^ realMBeta q m) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (hY.le.trans hy.1) hy.2 (one_div_nonneg.mpr hβ.le)) hcoeff
    _ = X := realM_powerCurve_endpoint hL hq hm hX

/-- Graph node L94-K (§4 L.110–120): the uniform power bound instantiated
on the exact real-m source triangle. The cases ρ=1 and ρ=1/2 are respectively
parts (i) and (ii), with constants fixed before X and the terminal cutoff Y.
The source range m≥2 is included in the stronger m>0 statement. -/
theorem l94K_realM {L q m b e ρ : ℝ}
    (hL : 0 < L) (hq : 0 < q) (hm : 0 < m) (hb : -1 < b) (hρ : 0 < ρ)
    (hE : 0 < (e + 1) * ρ + realMBeta q m * (b + 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ X Y : ℝ, 0 < X → 0 < Y →
      Y ≤ vCurveCoefficient L q m * X ^ realMBeta q m →
      IntervalIntegrable
        (fun y => y ^ b * (∫ x in powerCurve (uCurveCoefficient L q) (realMBeta q m) y..X,
          x ^ e) ^ ρ) MeasureTheory.volume Y
        (vCurveCoefficient L q m * X ^ realMBeta q m) ∧
      (∫ y in Y..(vCurveCoefficient L q m * X ^ realMBeta q m),
        y ^ b * (∫ x in powerCurve (uCurveCoefficient L q) (realMBeta q m) y..X,
          x ^ e) ^ ρ) ≤ C * X ^ ((e + 1) * ρ + realMBeta q m * (b + 1)) := by
  have hK := curveK_pos (q := q) hL
  have hC : 0 < vCurveCoefficient L q m := Real.rpow_pos_of_pos hK _
  have hc : 0 < uCurveCoefficient L q := Real.rpow_pos_of_pos hK _
  obtain ⟨C, hCpos, hbound⟩ := l94K (realMBeta_pos hq hm) hb hρ hC hc hE
  exact ⟨C, hCpos, fun X Y hX hY hYtop =>
    hbound X Y _ _ (realM_isPowerTriangle hL hq hm hX hY hYtop)⟩

end CriticalCollapse.RiiX2
