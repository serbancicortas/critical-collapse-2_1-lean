module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.Rrx294

/-- Graph node R63B-3: the final
energy-supremum inequality closes with an explicit uniform coefficient. -/
theorem r63b3_energyAbsorption {M F C : ℝ} (hM : 0 ≤ M)
    (hineq : M ≤ F + C * Real.sqrt M + M / 2) :
    M ≤ 4 * F + 4 * C ^ 2 := by
  have hs := Real.sq_sqrt hM
  have hsq := sq_nonneg (Real.sqrt M - 2*C)
  nlinarith

/-- Graph nodes STRIP2-B / STRIP2-G: a finite bootstrap or normalized supremum is absorbed once
its source coefficient is at most one half. -/
theorem strip2_absorbFinite {X C q : ℝ} (hX : 0 ≤ X) (hq : q ≤ 1/2)
    (hineq : X ≤ C + q * X) : X ≤ 2*C := by
  nlinarith [mul_le_mul_of_nonneg_right hq hX]

/-- Graph node STRIP2-B: the actual source
constant order chooses one common M before shrinking the four remainder
coefficients. Each leading term plus its remainder is then at most M/2. -/
theorem strip2_commonBootstrapConstant (C1 C2 C3 C4 : ℝ) :
    ∃ M > 0, ∀ R1 R2 R3 R4 : ℝ,
      R1 ≤ M/4 → R2 ≤ M/4 → R3 ≤ M/4 → R4 ≤ M/4 →
      C1+R1 ≤ M/2 ∧ C2+R2 ≤ M/2 ∧ C3+R3 ≤ M/2 ∧ C4+R4 ≤ M/2 := by
  let A := max (1 : ℝ) (max C1 (max C2 (max C3 C4)))
  have hA1 : 1 ≤ A := le_max_left _ _
  have h1 : C1 ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have h2 : C2 ≤ A := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h3 : C3 ≤ A := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))
  have h4 : C4 ≤ A := (le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨4*A, by linarith, ?_⟩
  intro R1 R2 R3 R4 hR1 hR2 hR3 hR4
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

end CriticalCollapse.Rrx294
