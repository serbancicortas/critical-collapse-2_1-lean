module

public import Mathlib

@[expose] public section

namespace CriticalCollapse.NonColl

/-- L1294-CLOSE §3: `q=c²=1-t`, where `t=1/(2m)`. -/
noncomputable def l94Q (t : ℝ) : ℝ := 1 - t

/-- L1294-CLOSE §§0,3: the source exponent `α=q(q+1)`. -/
noncomputable def l94Alpha (t : ℝ) : ℝ := l94Q t * (l94Q t + 1)

/-- L1294-CLOSE §§0,3: the source curve exponent `β=2-α`. -/
noncomputable def l94Beta (t : ℝ) : ℝ := 2 - l94Alpha t

/-- L1294-CLOSE §3: the first bootstrap exponent `δ₁=2+t-t²/2`. -/
noncomputable def l94Delta1 (t : ℝ) : ℝ := 2 + t - t ^ 2 / 2

/-- L1294-CLOSE §3: the second bootstrap exponent `δ₂=5t/2-t²`. -/
noncomputable def l94Delta2 (t : ℝ) : ℝ := 5 * t / 2 - t ^ 2

/-- L1294-CLOSE §3.4: the common positive slack `μ=t/2-t²/4`. -/
noncomputable def l94Mu (t : ℝ) : ℝ := t / 2 - t ^ 2 / 4

/-- RR64B-CLOSE §§3.2–3.3 and RR-64-B §3.4: the thirteen actual bulk
output powers, in source order (seven A1 rows, then six A2 rows). These
are the displayed computations, rather than the slack polynomials. -/
noncomputable def l94BulkExponent (t : ℝ) : Fin 13 → ℝ :=
  let q := l94Q t
  let a := l94Alpha t
  let d1 := l94Delta1 t
  let d2 := l94Delta2 t
  ![(d1 + d2 + q + 5 - a) / 2,
    (d1 + d2 + q + 1 + a) / 2,
    (d1 + (2 + 2 * t - t ^ 2)) / 2,
    d1 + q + 1,
    (d1 + 3 * q + a + 1) / 2,
    (d1 + d2 + q + 5 - a) / 2,
    (d1 + 4 + 2 * q - a) / 2,
    (d1 + d2 + q + 1 - a) / 2,
    d2 / 2 + q + 2 - a,
    d2 / 2 + 2 * q + 1,
    (d1 + d2 + 3 * q + 3 - a) / 2,
    d2 + q + 3 - a,
    (d2 + 3 * q + 5 - 2 * a) / 2]

/-- RR64B-CLOSE §§3.2–3.3: the target is δ₁ for rows 1–7 and δ₂ for rows 8–13. -/
noncomputable def l94BulkTarget (t : ℝ) (i : Fin 13) : ℝ :=
  if i.val < 7 then l94Delta1 t else l94Delta2 t

/-- Graph node L94-MARGINS (L1294-CLOSE §3): the real-m range is exactly
`0<t≤1/4`; no integer parameter or uniform margin at infinity is used. -/
theorem l94Margins_parameter {m : ℝ} (hm : 2 ≤ m) :
    0 < 1 / (2 * m) ∧ 1 / (2 * m) ≤ 1 / 4 := by
  have hden : 0 < 2 * m := by linarith
  constructor
  · exact one_div_pos.mpr hden
  · apply (div_le_iff₀ hden).2
    linarith

/-- Graph node L94-MARGINS (L1294-CLOSE §3.1–3.3): preliminary, four
Lemma J, both boundary-flux, and initial/improvement margins are positive. -/
theorem l94Margins_preliminaryJFlux {t : ℝ} (ht : 0 < t) (ht4 : t ≤ 1 / 4) :
    0 < l94Beta t ∧ 0 < l94Mu t ∧
    0 < l94Q t + 1 + l94Beta t - 2 ∧
    0 < (l94Q t + 1) / 2 - l94Beta t ∧
    0 < 1 + l94Delta2 t / 2 - l94Beta t ∧
    0 < (l94Delta1 t + l94Beta t) / 2 - l94Beta t ∧
    0 < (l94Delta1 t + l94Delta2 t + 3 - l94Q t - l94Alpha t) / 2 -
      l94Beta t ∧
    0 < (2 + 2 * t - t ^ 2) - l94Delta1 t ∧
    0 < (3 + l94Q t - 2 * l94Alpha t) - l94Delta2 t ∧
    0 < l94Beta t / 2 := by
  have ht2 : t ^ 2 ≤ t / 4 := by nlinarith
  dsimp [l94Beta, l94Alpha, l94Q, l94Mu, l94Delta1, l94Delta2]
  and_intros <;> nlinarith [sq_nonneg t]

/-- Graph node L94-MARGINS (L1294-CLOSE §3.4): each of the thirteen
source bulk exponents exceeds its target by at least μ(t)>0. -/
theorem l94Margins_bulk {t : ℝ} (ht : 0 < t) (ht4 : t ≤ 1 / 4) :
    0 < l94Mu t ∧ ∀ i : Fin 13,
      l94Mu t ≤ l94BulkExponent t i - l94BulkTarget t i := by
  have ht2 : t ^ 2 ≤ t / 4 := by nlinarith
  refine ⟨(l94Margins_preliminaryJFlux ht ht4).2.1, ?_⟩
  intro i
  fin_cases i <;>
    norm_num [l94BulkExponent, l94BulkTarget, l94Mu, l94Delta1,
      l94Delta2, l94Alpha, l94Q] <;> nlinarith [sq_nonneg t]

/-- Graph node L94-MARGINS ( §4): all six other A1
rows strictly exceed the stronger forcing scale p=2+2t-t². Row 3 is
handled with the actual energy and Young absorption, not that comparison. -/
theorem l94Margins_strongerA1 {t : ℝ} (ht : 0 < t) (ht4 : t ≤ 1 / 4) :
    ∀ i : Fin 7, i.val ≠ 2 →
      2 + 2 * t - t ^ 2 < l94BulkExponent t ⟨i.val, by omega⟩ := by
  have ht2 : t ^ 2 ≤ t / 4 := by nlinarith
  intro i hi
  fin_cases i <;>
    norm_num [l94BulkExponent, l94Delta1, l94Delta2, l94Alpha, l94Q] at * <;>
    nlinarith [sq_nonneg t]

/-- Graph node L94-MARGINS (L1294-CLOSE §3, integrability audit): the
u powers, pointwise negative powers, and β times each remaining
V-integrability denominator have the required strict signs. Rows 3 and 9
have positive L94-K output powers without requiring e<-1. -/
theorem l94Margins_integrability {t : ℝ} (ht : 0 < t) (ht4 : t ≤ 1 / 4) :
    let q := l94Q t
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
    0 < q + 2 - a := by
  have ht2 : t ^ 2 ≤ t / 4 := by nlinarith
  dsimp [l94Q, l94Alpha, l94Beta]
  and_intros <;> nlinarith [sq_nonneg t]

/-- Graph node L94-MARGINS ( §4): the retained A1
absorption step, applied to A=C X^p and B=C X^(p/2), yields E=O(X^p).
This purely algebraic form keeps the actual energy under its square root. -/
theorem l94Margins_absorb {E A B : ℝ} (hE : 0 ≤ E)
    (h : E ≤ A + B * Real.sqrt E) : E ≤ 2 * A + B ^ 2 := by
  have hs := Real.sq_sqrt hE
  nlinarith [sq_nonneg (Real.sqrt E - B)]

/-- Graph node L94-MARGINS (L1294-CLOSE §§0,3): identify the source m
formulas and positive slack; the constant is fixed for each real m≥2. -/
theorem l94Margins_realM {m : ℝ} (hm : 2 ≤ m) :
    l94Q (1 / (2 * m)) = (2 * m - 1) / (2 * m) ∧
    l94Beta (1 / (2 * m)) = (6 * m - 1) / (4 * m ^ 2) ∧
    l94Delta1 (1 / (2 * m)) = 2 + (4 * m - 1) / (8 * m ^ 2) ∧
    l94Delta2 (1 / (2 * m)) = (5 * m - 1) / (4 * m ^ 2) ∧
    l94Mu (1 / (2 * m)) = (4 * m - 1) / (16 * m ^ 2) ∧
    0 < (4 * m - 1) / (16 * m ^ 2) ∧
    ∀ i : Fin 13, (4 * m - 1) / (16 * m ^ 2) ≤
      l94BulkExponent (1 / (2 * m)) i - l94BulkTarget (1 / (2 * m)) i := by
  have hm0 : m ≠ 0 := by linarith
  have hp := l94Margins_parameter hm
  have hmu : l94Mu (1 / (2 * m)) = (4 * m - 1) / (16 * m ^ 2) := by
    dsimp [l94Mu]; field_simp; ring
  refine ⟨?_, ?_, ?_, ?_, hmu, ?_, ?_⟩
  · dsimp [l94Q]; field_simp
  · dsimp [l94Beta, l94Alpha, l94Q]; field_simp; ring
  · dsimp [l94Delta1]; field_simp; ring
  · dsimp [l94Delta2]; field_simp; ring
  · rw [← hmu]
    exact (l94Margins_bulk hp.1 hp.2).1
  · rw [← hmu]
    exact (l94Margins_bulk hp.1 hp.2).2

end CriticalCollapse.NonColl
