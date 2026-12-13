module

public import CriticalCollapse.Proofs.BnChainA.MassPredecessorAlgebra

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology

/-- Graph node BN-03, uniform local
error estimate. The coefficient and epsilon threshold are fixed using
only a, Lambda and the source error cap M, before ANY source fields,
cone or error functions are supplied. -/
theorem bn03_uniform_normalized_control (a Λ M : ℝ) :
    ∃ K > 0, ∃ ε₀ > 0, ∀ ε ∈ Ioo (0:ℝ) ε₀, ∀ g d e : ℝ,
      |g| ≤ M*ε → |d| ≤ M*ε → |e| ≤ M*ε →
      |bn03NormalizedMass a Λ (ε,g,d,e)-(-8/(a+2)+1/4)| ≤ K*ε := by
  have hf : DifferentiableAt ℝ (bn03NormalizedMass a Λ) 0 := by
    unfold bn03NormalizedMass
    fun_prop (disch := norm_num)
  obtain ⟨B,hB,hbound⟩ := hf.isBigO_sub.exists_pos
  obtain ⟨δ,hδ,hball⟩ := Metric.eventually_nhds_iff.mp hbound.bound
  let A := max 1 M
  have hA : 0 < A := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨B*A,mul_pos hB hA,δ/A,div_pos hδ hA,?_⟩
  intro ε hε g d e hg hd he
  have hnorm : ‖(ε,g,d,e)‖ ≤ A*ε := by
    simp only [Prod.norm_def,Real.norm_eq_abs,abs_of_pos hε.1,max_le_iff]
    have hM : M*ε ≤ A*ε := mul_le_mul_of_nonneg_right (le_max_right _ _) hε.1.le
    exact ⟨by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (le_max_left (1:ℝ) M) hε.1.le,
      hg.trans hM,hd.trans hM,he.trans hM⟩
  have hsmall : ‖(ε,g,d,e)‖ < δ := hnorm.trans_lt
    ((lt_div_iff₀ hA).mp hε.2 |> fun hh => by simpa only [mul_comm] using hh)
  have hh := hball (by simpa only [dist_zero_right] using hsmall)
  simp only [sub_zero,Real.norm_eq_abs,bn03_normalized_mass_zero] at hh
  exact hh.trans (by nlinarith only [hnorm,hB])

end CriticalCollapse.BnChainA
