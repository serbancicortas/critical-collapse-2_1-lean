module

public import CriticalCollapse.Proofs.Elem.BN01

@[expose] public section
namespace CriticalCollapse.P66ExtA
open Set Filter Topology

/-- Graph node P66-JAC (P66-CLOSE §2.1, restricted-cone positivity).
Every fixed positive background threshold is attained by the
actual epsilon cutoff on one epsilon interval after the cone is fixed. -/
theorem cutoff_uniform_threshold {U ε₀ : ℝ} (hU : 0 < U) (hε₀ : 0 < ε₀) :
    ∃ δ ∈ Ioc (0 : ℝ) (min ε₀ 1), ∀ ε ∈ Ioo 0 δ,
      ε ∈ Ioo 0 ε₀ ∧ ε ≤ 1 ∧ |Elem.uEps ε| < U := by
  have ht : Tendsto (fun ε => |Elem.uEps ε|) (𝓝[>] 0) (𝓝 0) := by
    simpa only [abs_zero, Function.comp_def] using continuous_abs.continuousAt.tendsto.comp
      (Elem.bn01_tendsto_zero.mono_right nhdsWithin_le_nhds)
  have hev : ∀ᶠ ε in 𝓝[>] 0, |Elem.uEps ε| < U := ht.eventually (Iio_mem_nhds hU)
  obtain ⟨δ,hδ,hall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  refine ⟨min δ (min ε₀ 1),⟨lt_min hδ (lt_min hε₀ zero_lt_one),min_le_right _ _⟩,?_⟩
  intro ε hε
  have hε0 : ε < ε₀ := hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hε1 : ε ≤ 1 := hε.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  exact ⟨⟨hε.1,hε0⟩,hε1,hall ⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩⟩

/-- Graph node P52P (P66-BOOTSTRAP §0.6, U-1–U-9): finitely many
positive-power smallness requirements have a single positive threshold,
chosen before the cone endpoints and widths. This does not assume any
bootstrap estimate. -/
theorem finite_power_threshold {ι : Type*} [Fintype ι]
    (C θ B : ι → ℝ) (hθ : ∀ i, 0 < θ i) (hB : ∀ i, 0 < B i) :
    ∃ U ∈ Ioc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) U, ∀ i, C i*x^(θ i) ≤ B i := by
  have hlim (i : ι) : Tendsto (fun x : ℝ => C i*x^(θ i)) (𝓝 0) (𝓝 0) := by
    have hp : ContinuousAt (fun x : ℝ => x^(θ i)) 0 :=
      Real.continuousAt_rpow_const 0 (θ i) (Or.inr (hθ i).le)
    simpa only [Pi.mul_def, Real.zero_rpow (hθ i).ne', mul_zero] using
      ((continuousAt_const (y := C i)).mul hp).tendsto
  have hev : ∀ᶠ x in 𝓝 (0 : ℝ), ∀ i, C i*x^(θ i) < B i := by
    exact Filter.eventually_all.mpr (fun i => (hlim i).eventually (Iio_mem_nhds (hB i)))
  obtain ⟨δ,hδ,hall⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨min 1 (δ/2),⟨lt_min zero_lt_one (half_pos hδ),min_le_left _ _⟩,?_⟩
  intro x hx i
  apply (hall ?_ i).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
  exact (hx.2.trans (min_le_right _ _)).trans_lt (by linarith)

end CriticalCollapse.P66ExtA
