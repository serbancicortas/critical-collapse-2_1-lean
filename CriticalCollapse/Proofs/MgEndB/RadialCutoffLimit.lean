module

public import CriticalCollapse.Proofs.MgEndB.Exhaustion
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
namespace CriticalCollapse.MgEndB
open Set Filter Topology MeasureTheory

/-- MG-PSIp#gronwall: an exhausted nonnegative-radius set can be
completed by its centre when the density is zero there. Integrability is
proved on the completed set, rather than assumed at the omitted centre. -/
theorem integrableOn_extend_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S A : Set α} {f : α → ℝ} (hS : MeasurableSet S) (hA : MeasurableSet A)
    (hAS : A ⊆ S) (hi : IntegrableOn f A μ) (hz : ∀ x ∈ S \ A, f x = 0) :
    IntegrableOn f S μ ∧ (∫ x in S, f x ∂μ) = ∫ x in A, f x ∂μ := by
  have hd : IntegrableOn f (S \ A) μ := by
    apply (integrableOn_zero : IntegrableOn (fun _:α => (0:ℝ)) (S \ A) μ).congr_fun
      (fun x hx => (hz x hx).symm) (hS.diff hA)
  have hu := hi.union hd
  have he : A ∪ (S \ A) = S := by
    ext x
    constructor
    · rintro (hx | hx)
      · exact hAS hx
      · exact hx.1
    · intro hx
      by_cases hxA : x ∈ A
      · exact Or.inl hxA
      · exact Or.inr ⟨hx,hxA⟩
  rw [he] at hu
  exact ⟨hu,setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hS hAS hz⟩

/-- MG-PSIp#gronwall, MASS-GAP L1162: once exhaustion has proved
integrability, the actual radial cutoffs converge for the entire positive
cutoff filter. This is dominated convergence with the centre value zero. -/
theorem radial_cutoff_tendsto {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Set α} {f radius : α → ℝ} (hS : MeasurableSet S) (hr : Measurable radius)
    (hf : IntegrableOn f S μ) (hr0 : ∀ x ∈ S, 0 ≤ radius x)
    (hz : ∀ x ∈ S, radius x = 0 → f x = 0) :
    Tendsto (fun ε:ℝ => ∫ x in S ∩ {x | ε ≤ radius x}, f x ∂μ) (𝓝[>] 0)
      (𝓝 (∫ x in S, f x ∂μ)) := by
  let C := fun ε:ℝ => {x | ε ≤ radius x}
  have hCm (ε:ℝ) : MeasurableSet (C ε) := measurableSet_le measurable_const hr
  have hmeas : ∀ᶠ ε:ℝ in 𝓝[>] 0, AEStronglyMeasurable ((C ε).indicator f) (μ.restrict S) :=
    Eventually.of_forall (fun ε => (hf.indicator (hCm ε)).aestronglyMeasurable)
  have hbound : ∀ᶠ ε:ℝ in 𝓝[>] 0, ∀ᵐ x ∂μ.restrict S,
      ‖(C ε).indicator f x‖ ≤ ‖f x‖ :=
    Eventually.of_forall (fun _ => ae_of_all _ (fun _ => norm_indicator_le_norm_self _ _))
  have hlim : ∀ᵐ x ∂μ.restrict S,
      Tendsto (fun ε:ℝ => (C ε).indicator f x) (𝓝[>] 0) (𝓝 (f x)) := by
    apply ae_restrict_of_forall_mem hS
    intro x hx
    rcases eq_or_lt_of_le (hr0 x hx) with hzero | hpos
    · have hf0 := hz x hx hzero.symm
      have he : (fun ε:ℝ => (C ε).indicator f x) =ᶠ[𝓝[>] 0] (fun _ => f x) := by
        filter_upwards [self_mem_nhdsWithin] with ε hε
        have hε0 : 0 < ε := hε
        rw [indicator_of_notMem (show x ∉ C ε by change ¬ ε ≤ radius x; linarith only [hzero,hε0]),hf0]
      exact tendsto_const_nhds.congr' he.symm
    · have he : (fun ε:ℝ => (C ε).indicator f x) =ᶠ[𝓝[>] 0] (fun _ => f x) := by
        filter_upwards [(eventually_lt_nhds hpos).filter_mono nhdsWithin_le_nhds] with ε hε
        exact indicator_of_mem (show x ∈ C ε from hε.le) f
      exact tendsto_const_nhds.congr' he.symm
  have hh := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun x => ‖f x‖) hmeas hbound hf.norm hlim
  have he (ε:ℝ) : (∫ x, (C ε).indicator f x ∂μ.restrict S) =
      ∫ x in S ∩ {x | ε ≤ radius x}, f x ∂μ := by
    rw [integral_indicator (hCm ε),Measure.restrict_restrict (hCm ε),inter_comm]
  simpa only [he] using hh

end CriticalCollapse.MgEndB
