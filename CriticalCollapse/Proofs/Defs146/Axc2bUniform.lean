module

public import CriticalCollapse.Proofs.Defs146.Axc2bSolve

@[expose] public section

namespace CriticalCollapse.Defs146

open Set Filter Topology Bnc04c

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.806), analysis step:
norm convergence in the bounded pointwise-function space is uniform
convergence, so a norm limit of continuous fields remains continuous. -/
theorem gtCtAxc2b_continuous_of_norm_limit {α : Type*} [TopologicalSpace α]
    {f : ℕ → BoundedFields α} {g : BoundedFields α}
    (hf : ∀ n, Continuous (fun x => f n x)) (hlim : Tendsto f atTop (𝓝 g)) :
    Continuous (fun x => g x) := by
  have hu : TendstoUniformly (fun n x => f n x) (fun x => g x) atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    have he := (Metric.tendsto_nhds.mp hlim) ε hε
    filter_upwards [he] with n hn x
    have hb := lp.norm_apply_le_norm ENNReal.top_ne_zero (g-f n) x
    rw [dist_eq_norm] at hn ⊢
    have heq : ‖g-f n‖ = ‖f n-g‖ := norm_sub_rev _ _
    rw [heq] at hb
    exact hb.trans_lt hn
  exact hu.continuous (Eventually.of_forall hf).frequently

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.806), analysis step:
a strict bounded-function contraction which preserves continuity has a
continuous Neumann-series solution for every continuous forcing. -/
theorem gtCtAxc2b_inverse_continuous {α : Type*} [TopologicalSpace α]
    (T : BoundedFields α →L[ℝ] BoundedFields α) (hT : ‖T‖ < 1)
    (hpres : ∀ f : BoundedFields α, Continuous (fun x => f x) →
      Continuous (fun x => T f x))
    (b : BoundedFields α) (hb : Continuous (fun x => b x)) :
    Continuous (fun x => Ring.inverse (1-T) b x) := by
  have hp : ∀ n : ℕ, Continuous (fun x => (T^n) b x) := by
    intro n
    induction n with
    | zero => simpa using hb
    | succ n ih =>
      simpa only [pow_succ',mul_apply_eq_comp] using hpres ((T^n) b) ih
  have hs := (ContinuousLinearMap.apply ℝ (BoundedFields α) b).hasSum
    (hasSum_geom_series_inverse T hT)
  apply gtCtAxc2b_continuous_of_norm_limit
    (f := fun n => ∑ i ∈ Finset.range n, (T^i) b)
  · intro n
    simpa only [lp.coeFn_sum,Finset.sum_apply] using
      continuous_finsetSum (Finset.range n) (fun i _ => hp i)
  · exact hs.tendsto_sum_nat

end CriticalCollapse.Defs146
