module

public import CriticalCollapse.Proofs.Ready141.Axc2bConstants
public import CriticalCollapse.Proofs.Elem.LoopBanach

@[expose] public section
namespace CriticalCollapse.B03265

/-- Graph node BNC09-03, order-two step (GT-CT-AXC2b): the exact flat factor is below 1/3. -/
theorem bnc0903_flat_orderTwo_lt_third : Ready141.gtCtAxc2bFlatFactor < 1/3 := by
  have hs : 0 < Real.sqrt 2 := by positivity
  have hsq : Real.sqrt 2 < 3/2 := by
    apply (Real.sqrt_lt (by norm_num : (0:ℝ)≤2) (by norm_num : (0:ℝ)≤3/2)).2
    norm_num
  have hi : (2/3:ℝ) < 1/Real.sqrt 2 := (lt_div_iff₀ hs).2 (by linarith)
  unfold Ready141.gtCtAxc2bFlatFactor
  linarith

/-- Graph node BNC09-03, order-two step (GT-CT-AXC2b): the normalized slope a=1/2 gives coefficient
208N, and the source smallness 208N eta≤1/2 makes the loop factor
strictly less than 1/2, uniformly in the rectangle size. -/
theorem bnc0903_orderTwo_factor {N η : ℝ} (hsmall : 208*N*η ≤ 1/2) :
    Ready141.gtCtAxc2bFlatFactor*(1+208*N*η) < 1/2 := by
  have hf0 := Ready141.gtCtAxc2bFlatFactor_bounds.1
  have hf := bnc0903_flat_orderTwo_lt_third
  have h := mul_le_mul_of_nonneg_left (show 1+208*N*η ≤ 3/2 by linarith) hf0.le
  nlinarith

/-- Graph node BNC09-03, order-two step:
the actual AXC2b cutoff at a=1/2 enforces 208N eta≤1/2.
This is independent of any upper bound for the top-order data. -/
theorem bnc0903_orderTwo_cutoff {N η : ℝ} (hN : 0 ≤ N)
    (hη : η ≤ (1/2:ℝ)/(104*(2*N+1))) : 208*N*η ≤ 1/2 := by
  have hd : 0 < 104*(2*N+1) := by positivity
  have hh := (le_div_iff₀ hd).mp hη
  by_cases hη0 : 0 ≤ η
  · nlinarith
  · have hprod := mul_nonpos_of_nonneg_of_nonpos (by positivity : (0:ℝ)≤208*N)
      (le_of_not_ge hη0)
    linarith

/-- Graph node BNC09-03, order-two loop:
the two-step operator bound supplied by GT-CT-AXC2b gives an
inverse bounded by 2(1+C), using the landed loop Banach lemma. -/
theorem bnc0903_orderTwo_resolvent {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (A : E →L[ℝ] E) {C N η : ℝ}
    (hA : ‖A‖ ≤ C) (hsmall : 208*N*η ≤ 1/2)
    (hloop : ‖A^2‖ ≤ Ready141.gtCtAxc2bFlatFactor*(1+208*N*η)) :
    IsUnit (1-A) ∧ ‖Ring.inverse (1-A)‖ ≤ 2*(1+C) := by
  obtain ⟨hu,hn⟩ := Elem.bnc09_04_loopBanach A C (1/2) 2 hA
    (hloop.trans (bnc0903_orderTwo_factor hsmall).le) (by norm_num)
  refine ⟨hu,?_⟩
  convert hn using 1
  simp [Finset.sum_range_succ]
  ring

end CriticalCollapse.B03265
