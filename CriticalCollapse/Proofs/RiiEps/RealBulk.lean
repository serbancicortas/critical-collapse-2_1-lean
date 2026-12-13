module

public import Mathlib

@[expose] public section

namespace CriticalCollapse.RiiEps

/-- Source: the real-m value of c squared. -/
noncomputable def squareParameter (m : ℝ) : ℝ := 1-1/(2*m)

/-- Source: alpha=c²(c²+1) at real m. -/
noncomputable def alphaParameter (m : ℝ) : ℝ := squareParameter m*(squareParameter m+1)

/-- Source: the first energy exponent delta_1(m). -/
noncomputable def energyOne (m : ℝ) : ℝ := 2+(4*m-1)/(8*m^2)

/-- Source: the second energy exponent delta_2(m). -/
noncomputable def energyTwo (m : ℝ) : ℝ := (5*m-1)/(4*m^2)

/-- Source: the common exponent margin mu(n). -/
noncomputable def bulkMargin (n : ℝ) : ℝ := (4*n-1)/(16*n^2)

/-- Graph node RIIE1-TRERUN: uniform elementary ranges
for the real parameters in every row of the two energy tables. -/
theorem real_bulk_ranges {m : ℝ} (hm : (199/50 : ℝ) ≤ m) :
    (437/500 : ℝ) ≤ squareParameter m ∧ squareParameter m ≤ 1 ∧
    (163/100 : ℝ) ≤ alphaParameter m ∧ alphaParameter m ≤ 2 ∧
    2 ≤ energyOne m ∧ energyOne m ≤ 53/25 ∧
    0 ≤ energyTwo m ∧ energyTwo m ≤ 31/100 ∧
    0 < bulkMargin m ∧ bulkMargin m ≤ 1/16 := by
  have hm0 : 0 < m := by linarith
  have hm2 : 0 < 2*m := by positivity
  have h8 : 0 < 8*m^2 := by positivity
  have h4 : 0 < 4*m^2 := by positivity
  have h16 : 0 < 16*m^2 := by positivity
  have hinv : 1/(2*m) ≤ 63/500 := (div_le_iff₀ hm2).mpr (by nlinarith)
  have hinv0 : 0 ≤ 1/(2*m) := by positivity
  have ha0 : 437/500 ≤ squareParameter m := by unfold squareParameter; linarith
  have ha1 : squareParameter m ≤ 1 := by unfold squareParameter; linarith
  have hα0 : 163/100 ≤ alphaParameter m := by unfold alphaParameter; nlinarith
  have hα1 : alphaParameter m ≤ 2 := by
    unfold alphaParameter
    nlinarith [mul_nonneg (sub_nonneg.mpr ha1) (show 0 ≤ squareParameter m+1 by linarith)]
  have hδ10 : 2 ≤ energyOne m := by
    unfold energyOne
    have : 0 ≤ (4*m-1)/(8*m^2) := div_nonneg (by linarith) h8.le
    linarith
  have hδ11 : energyOne m ≤ 53/25 := by
    unfold energyOne
    have : (4*m-1)/(8*m^2) ≤ 3/25 := (div_le_iff₀ h8).mpr (by
      nlinarith [sq_nonneg (m-199/50)])
    linarith
  have hδ20 : 0 ≤ energyTwo m := div_nonneg (by linarith) h4.le
  have hδ21 : energyTwo m ≤ 31/100 := (div_le_iff₀ h4).mpr (by
    nlinarith [sq_nonneg (m-199/50)])
  have hμ0 : 0 < bulkMargin m := div_pos (by linarith) h16
  have hμ1 : bulkMargin m ≤ 1/16 := (div_le_iff₀ h16).mpr (by
    nlinarith [sq_nonneg (m-199/50)])
  exact ⟨ha0,ha1,hα0,hα1,hδ10,hδ11,hδ20,hδ21,hμ0,hμ1⟩

/-- Graph node RIIE1-TRERUN:
the common margin at n is no larger than the margin at any m≤n in the rerun range. -/
theorem real_bulk_margin_antitone {m n : ℝ} (hm : (199/50 : ℝ) ≤ m) (hmn : m ≤ n) :
    bulkMargin n ≤ bulkMargin m := by
  have hm0 : 0 < m := by linarith
  have hn0 : 0 < n := hm0.trans_le hmn
  have heq : bulkMargin m-bulkMargin n =
      (n-m)*(4*m*n-m-n)/(16*m^2*n^2) := by
    unfold bulkMargin
    field_simp
    ring
  have hquad : 0 ≤ 4*m*n-m-n := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hmn) (show 0 ≤ 4*m-1 by linarith),
      sq_nonneg (m-199/50)]
  have hnonneg : 0 ≤ (n-m)*(4*m*n-m-n)/(16*m^2*n^2) :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hmn) hquad) (by positivity)
  linarith

/-- Graph node RIIE1-TRERUN:
all displayed bulk energy powers exceed their corresponding targets by the
same positive margin at n, uniformly for real m in the rerun interval.
This is the exponent table, not an assumption that the PDE integral estimates hold. -/
theorem real_bulk_exponent_table {m n : ℝ} (hm : (199/50 : ℝ) ≤ m) (hmn : m ≤ n) :
    let a := squareParameter m
    let alpha := alphaParameter m
    let d1 := energyOne m
    let d2 := energyTwo m
    let mu := bulkMargin n
    0 < mu ∧
    d1+mu ≤ 2+(4*m-1)/(4*m^2) ∧
    d1+mu ≤ (d1+d2+a+5-alpha)/2 ∧
    d1+mu ≤ (d1+d2+a+1+alpha)/2 ∧
    d1+mu ≤ d1/2+1+(4*m-1)/(8*m^2) ∧
    d1+mu ≤ d1+a+1 ∧
    d1+mu ≤ (d1+3*a+alpha+1)/2 ∧
    d1+mu ≤ (d1+4+2*a-alpha)/2 ∧
    d2+mu ≤ (5*m-1)/(2*m^2) ∧
    d2+mu ≤ (d1+d2+a+1-alpha)/2 ∧
    d2+mu ≤ d2/2+a+2-alpha ∧
    d2+mu ≤ d2/2+2*a+1 ∧
    d2+mu ≤ (d1+d2+3*a+3-alpha)/2 ∧
    d2+mu ≤ d2+a+3-alpha ∧
    d2+mu ≤ (d2+3*a+5-2*alpha)/2 := by
  dsimp only
  obtain ⟨ha0,ha1,hα0,hα1,hd10,hd11,hd20,hd21,hm0,hm1⟩ := real_bulk_ranges hm
  have hmnμ := real_bulk_margin_antitone hm hmn
  have hn : 199/50 ≤ n := hm.trans hmn
  have hnμ := (real_bulk_ranges hn).2.2.2.2.2.2.2.2
  have he1 : 2+(4*m-1)/(4*m^2) = energyOne m+2*bulkMargin m := by
    unfold energyOne bulkMargin
    ring
  have he2 : energyOne m/2+1+(4*m-1)/(8*m^2) = energyOne m+bulkMargin m := by
    unfold energyOne bulkMargin
    ring
  have he3 : (5*m-1)/(2*m^2) = 2*energyTwo m := by unfold energyTwo; ring
  have hd2μ : bulkMargin m ≤ energyTwo m := by
    have hden : 0 < 16*m^2 := by
      have : 0 < m := by linarith
      positivity
    have heq : energyTwo m-bulkMargin m = (16*m-3)/(16*m^2) := by
      unfold energyTwo bulkMargin
      ring
    have : 0 ≤ (16*m-3)/(16*m^2) := div_nonneg (by linarith) hden.le
    linarith
  rw [he1, he2, he3]
  refine ⟨hnμ.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals linarith [hnμ.2]

end CriticalCollapse.RiiEps
