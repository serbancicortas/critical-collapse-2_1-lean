module

public import CriticalCollapse.Proofs.AxcK.LemmaK
public import CriticalCollapse.Proofs.AxcK3.LemmaK
public import CriticalCollapse.Proofs.Elem.LoopBanach

@[expose] public section
namespace CriticalCollapse.B03265
open AxcK

/-- Graph node BNC09-03, order-one kernel repair
( BNC09-03 NOTE, CTMAIN-ORDER Part B C-4): the
variable-coefficient two-step factor at theta0=0.027 is strictly
below 0.684, so the loop is contractive at the source cutoff. -/
theorem bnc0903_kernel_at_cutoff : axcLambda (27/1000) < 684/1000 := by
  have hs : Real.sqrt (axcRho (27 / 1000)) ≤ (10274 : ℝ) / 10000 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · norm_num [axcRho]
  have hr : axcRho (27 / 1000) ^ 2 ≤ (111408 : ℝ) / 100000 := by
    norm_num [axcRho]
  have hpi : Real.pi / 2 < (15708 : ℝ) / 10000 := by
    have := Real.pi_lt_d4
    norm_num at this ⊢
    linarith
  have hfac : Real.sqrt (axcRho (27 / 1000)) * (Real.pi / 2) - 1 ≤
      (61384 : ℝ) / 100000 := by
    have h := mul_le_mul hs hpi.le (by positivity : 0 ≤ Real.pi / 2)
      (by positivity : 0 ≤ (10274 : ℝ) / 10000)
    nlinarith
  unfold axcLambda
  have hfac0 : 0 ≤ Real.sqrt (axcRho (27 / 1000)) * (Real.pi / 2) - 1 := by
    have hp : (1 : ℝ) ≤ Real.pi / 2 := Real.one_le_pi_div_two
    have hrho1 : (1 : ℝ) ≤ axcRho (27 / 1000) := by norm_num [axcRho]
    have hs1 : (1 : ℝ) ≤ Real.sqrt (axcRho (27 / 1000)) := by
      have h := Real.sqrt_le_sqrt hrho1
      simpa using h
    nlinarith
  have hmul := mul_le_mul hr hfac hfac0
    (by positivity : 0 ≤ (111408 : ℝ) / 100000)
  norm_num at hmul ⊢
  nlinarith [hmul]

/-- Graph node BNC09-03, order-one kernel repair
( BNC09-03 NOTE): every theta in the source interval
[0,0.027] has the same strict 0.684 two-step upper bound. -/
theorem bnc0903_kernel_bound {θ : ℝ} (hθ : θ ∈ Set.Icc (0:ℝ) (27/1000)) :
    axcLambda θ < 684/1000 := by
  have hm := AxcK3Verified.gtAxcK4.2.2.1
    ⟨hθ.1,hθ.2.trans (by norm_num)⟩
    (show (27/1000:ℝ) ∈ Set.Icc 0 (1/2) by norm_num) hθ.2
  exact hm.trans_lt bnc0903_kernel_at_cutoff

/-- Graph node BNC09-03, order-one loop repair
( BNC09-03 NOTE): the loop resolvent
exists at kappa=0.684, with explicit bound (250/79)(1+C). -/
theorem bnc0903_orderOne_resolvent {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (A : E →L[ℝ] E) {C θ : ℝ}
    (hθ : θ ∈ Set.Icc (0:ℝ) (27/1000)) (hA : ‖A‖ ≤ C)
    (hloop : ‖A^2‖ ≤ axcLambda θ) :
    IsUnit (1-A) ∧ ‖Ring.inverse (1-A)‖ ≤ (250/79:ℝ)*(1+C) := by
  obtain ⟨hu,hn⟩ := Elem.bnc09_04_loopBanach A C (684/1000) 2 hA
    (hloop.trans (bnc0903_kernel_bound hθ).le) (by norm_num)
  refine ⟨hu,?_⟩
  convert hn using 1
  simp [Finset.sum_range_succ]
  ring

end CriticalCollapse.B03265
