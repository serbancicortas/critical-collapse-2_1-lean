module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.RrChainA

/-- RR-63B-STEPS L94–106, Table T2: radius exponents of its thirteen
monomials, splitting T2-4 and T2-L1 into their two displayed weights. -/
noncomputable def tableT2Radius : Fin 13 → ℝ :=
  ![2, 1, 5, 1/2, 1/2, 5/2, 1, 3/2, 1/2, 0, 1, 0, 0]

/-- RR-63B-STEPS L94–106, Table T2: incoming-coordinate exponents,
with x=c^2 and delta_1(x)=(1-x)(3+2x)/2, in source row order. -/
noncomputable def tableT2U (x : ℝ) : Fin 13 → ℝ :=
  ![x, (1-x)*(3+2*x), 2*x-1, x+1, (1-x)*(3+2*x)/2,
    x-1/2, x+1, x, x+1, (1-x)*(3+2*x)/2+1/2, x+1/2, x+1, x+1]

/-- RR-63B-STEPS L94–106, Table T2: outgoing-coordinate exponents
of all thirteen source monomials, in the same row order. -/
noncomputable def tableT2V (x : ℝ) : Fin 13 → ℝ :=
  ![-x, 0, -2*x-1, -x, 0, -x-1/2, -x-1, -x-1, -x-2,
    -1/2, -x-1/2, -x-1, -x-2]

/-- Graph node R63B-2 (Table T2 L94–106): every radius exponent lies in [0,5]. -/
theorem r63b2_tableRadius (i : Fin 13) :
    0 ≤ tableT2Radius i ∧ tableT2Radius i ≤ 5 := by
  fin_cases i <;> norm_num [tableT2Radius]

/-- Graph node R63B-2 (Table T2 L94–106): every incoming exponent is nonnegative. -/
theorem r63b2_tableU_nonneg {x : ℝ} (hx0 : (3/4 : ℝ) ≤ x) (hx1 : x ≤ 1)
    (i : Fin 13) : 0 ≤ tableT2U x i := by
  have hδ : 0 ≤ (1-x)*(3+2*x) := mul_nonneg (by linarith) (by linarith)
  fin_cases i <;> norm_num [tableT2U] <;> linarith only [hx0,hδ]

/-- Graph node R63B-2 (Table T2 L94–118): the quadratic energy exponent
has Lipschitz constant five on the source compact interval. -/
theorem r63b2_energyExponentChange {x y eps : ℝ}
    (hy : (3/4 : ℝ) ≤ y) (hxy : y ≤ x) (hx : x ≤ 1)
    (hchange : x-y ≤ 2*eps) :
    -(10*eps) ≤ (1-x)*(3+2*x)-(1-y)*(3+2*y) ∧
    (1-x)*(3+2*x)-(1-y)*(3+2*y) ≤ 10*eps := by
  have hd : 0 ≤ x-y := sub_nonneg.mpr hxy
  have hfac : 0 ≤ 1+2*x+2*y := by linarith
  have hfac5 : 1+2*x+2*y ≤ 5 := by linarith
  have hprod0 := mul_nonneg hd hfac
  have hprod5 := mul_le_mul_of_nonneg_left hfac5 hd
  constructor <;> nlinarith only [hprod0,hprod5,hchange,hd]

/-- Graph node R63B-2 (Table T2 L94–118): all thirteen incoming/outgoing
exponent changes obey the corrected bound 2L epsilon, L=5. -/
theorem r63b2_tableChanges {x y eps : ℝ}
    (hy : (3/4 : ℝ) ≤ y) (hxy : y ≤ x) (hx : x ≤ 1)
    (heps : 0 ≤ eps) (hchange : x-y ≤ 2*eps) (i : Fin 13) :
    |tableT2U x i-tableT2U y i| ≤ 10*eps ∧
    |tableT2V x i-tableT2V y i| ≤ 10*eps := by
  obtain ⟨hδlo,hδhi⟩ := r63b2_energyExponentChange hy hxy hx hchange
  fin_cases i <;> norm_num [tableT2U,tableT2V]
  all_goals simp only [abs_le]
  all_goals repeat' constructor
  all_goals linarith only [hxy,heps,hchange,hδlo,hδhi]

/-- Graph node R63B-2, complete Table T2 exponent check (L94–118):
all required signs, radius upper bounds, and exponent perturbations. -/
theorem r63b2_tableExponents {x y eps : ℝ}
    (hy : (3/4 : ℝ) ≤ y) (hxy : y ≤ x) (hx : x ≤ 1)
    (heps : 0 ≤ eps) (hchange : x-y ≤ 2*eps) :
    ∀ i : Fin 13,
      0 ≤ tableT2Radius i ∧ tableT2Radius i ≤ 5 ∧
      0 ≤ tableT2U x i ∧ 0 ≤ tableT2U y i ∧
      |tableT2U x i-tableT2U y i| ≤ 10*eps ∧
      |tableT2V x i-tableT2V y i| ≤ 10*eps := by
  intro i
  exact ⟨(r63b2_tableRadius i).1,(r63b2_tableRadius i).2,
    r63b2_tableU_nonneg (hy.trans hxy) hx i,
    r63b2_tableU_nonneg hy (hxy.trans hx) i,
    r63b2_tableChanges hy hxy hx heps hchange i⟩

end CriticalCollapse.RrChainA
