module

public import CriticalCollapse.Proofs.O2Chain.Algebra

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set Filter Topology

/-- Graph node O2-BOOT, constant-choice helper (RR-O2 §6.3): finitely many
positive-power errors can all be made small after their coefficients have been
fixed, while retaining every previously fixed positive supplier cutoff. -/
theorem o2Boot_chooseSmallness {ι : Type*} [Fintype ι]
    (C β : ι → ℝ) (hβ : ∀ i, 0 < β i) (Ubase : ℝ) (hUbase : 0 < Ubase) :
    ∃ U > 0, U ≤ Ubase ∧ ∀ i, ∀ x ∈ Ioc (0 : ℝ) U, C i * x ^ β i ≤ 1 := by
  have heach (i : ι) : ∀ᶠ x : ℝ in 𝓝 0, C i * x ^ β i < 1 := by
    have hc : ContinuousAt (fun x : ℝ => C i * x ^ β i) 0 :=
      continuousAt_const.mul (continuousAt_id.rpow_const (Or.inr (hβ i).le))
    have ht : Tendsto (fun x : ℝ => C i * x ^ β i) (𝓝 0) (𝓝 0) := by
      simpa only [Real.zero_rpow (hβ i).ne', mul_zero] using hc.tendsto
    exact ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hall : ∀ᶠ x : ℝ in 𝓝 0, ∀ i ∈ (Finset.univ : Finset ι), C i * x ^ β i < 1 :=
    (eventually_all_finset _).mpr (fun i _ => heach i)
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp hall
  refine ⟨min Ubase (δ / 2), lt_min hUbase (by linarith), min_le_left _ _, ?_⟩
  intro i x hx
  apply le_of_lt
  apply hδsub _ i (Finset.mem_univ i)
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx.1]
  have hxδ := hx.2.trans (min_le_right Ubase (δ / 2))
  linarith

/-- Graph node O2-MJ, power-absorption helper (RR-O2 §4.4): a spare positive
power removes the bootstrap-dependent coefficient after choosing `u_O2`.
`κ` is the retained gain and `δ` is the spare gain `(2-α)/4`. -/
theorem o2Mj_absorbCoefficient (x κ δ A B ε J : ℝ) (hx : 0 < x)
    (hA : 0 ≤ A) (hε : 0 ≤ ε) (hsmall : B * x ^ δ ≤ 1)
    (hJ : |J| ≤ A * ε * x ^ κ + A * B * ε * x ^ (κ + δ)) :
    |J| ≤ 2 * A * ε * x ^ κ := by
  calc
    |J| ≤ A * ε * x ^ κ + A * B * ε * x ^ (κ + δ) := hJ
    _ = A * ε * x ^ κ + (A * ε * x ^ κ) * (B * x ^ δ) := by
      rw [Real.rpow_add hx]
      ring
    _ ≤ A * ε * x ^ κ + (A * ε * x ^ κ) * 1 := by
      gcongr
    _ = _ := by ring

end CriticalCollapse.O2Chain
