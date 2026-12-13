module

public import CriticalCollapse.Proofs.Mgi284.WeightedExhaustion

@[expose] public section
namespace CriticalCollapse.MgEndB
open Set Filter Topology MeasureTheory

/-- Monotone-convergence step for MG-PSIp#gronwall:
joint bounds for nonnegative slice and bulk energies imply their integrability
on the exhausted sets and the exact limiting joint bound. No finiteness of
either uncut integral is assumed. The error need only converge to zero. -/
theorem psi_joint_exhaustion {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {K : ℕ → Set α} {L : ℕ → Set β}
    {f : α → ℝ} {g : β → ℝ} {e : ℕ → ℝ} {a E : ℝ}
    (hKm : ∀ n, MeasurableSet (K n)) (hLm : ∀ n, MeasurableSet (L n))
    (hK : Monotone K) (hL : Monotone L)
    (hf : ∀ n, IntegrableOn f (K n) μ) (hg : ∀ n, IntegrableOn g (L n) ν)
    (hf0 : ∀ x ∈ ⋃ n, K n, 0 ≤ f x) (hg0 : ∀ x ∈ ⋃ n, L n, 0 ≤ g x)
    (hE : 0 ≤ E) (he : Tendsto e atTop (𝓝 0))
    (hbound : ∀ n, (∫ x in K n, f x ∂μ) + (∫ x in L n, g x ∂ν) ≤
      13 * (a + e n) * E) :
    IntegrableOn f (⋃ n, K n) μ ∧ IntegrableOn g (⋃ n, L n) ν ∧
    (∫ x in ⋃ n, K n, f x ∂μ) + (∫ x in ⋃ n, L n, g x ∂ν) ≤ 13 * a * E := by
  obtain ⟨M,hM⟩ := he.isBoundedUnder_le.bddAbove_range
  have hf0n : ∀ n, 0 ≤ ∫ x in K n, f x ∂μ := fun n =>
    setIntegral_nonneg (hKm n) (fun x hx => hf0 x (mem_iUnion.mpr ⟨n,hx⟩))
  have hg0n : ∀ n, 0 ≤ ∫ x in L n, g x ∂ν := fun n =>
    setIntegral_nonneg (hLm n) (fun x hx => hg0 x (mem_iUnion.mpr ⟨n,hx⟩))
  have hmajor : ∀ n, 13 * (a + e n) * E ≤ 13 * (a + M) * E := by
    intro n
    have hh : e n ≤ M := hM (mem_range_self n)
    gcongr
  have hfs : ∀ n, (∫ x in K n, f x ∂μ) ≤ 13 * (a + M) * E := by
    intro n
    have hh := (hbound n).trans (hmajor n)
    linarith only [hh,hg0n n]
  have hgs : ∀ n, (∫ x in L n, g x ∂ν) ≤ 13 * (a + M) * E := by
    intro n
    have hh := (hbound n).trans (hmajor n)
    linarith only [hh,hf0n n]
  have hfi := (Mgi284.mgH1Imp_integrable_exhaustion hKm hK hf hf0 hfs).1
  have hgi := (Mgi284.mgH1Imp_integrable_exhaustion hLm hL hg hg0 hgs).1
  have hft := tendsto_setIntegral_of_monotone hKm hK hfi
  have hgt := tendsto_setIntegral_of_monotone hLm hL hgi
  have hright : Tendsto (fun n => 13 * (a + e n) * E) atTop (𝓝 (13 * a * E)) := by
    simpa only [add_zero] using ((tendsto_const_nhds.add he).const_mul 13).mul_const E
  exact ⟨hfi,hgi,le_of_tendsto_of_tendsto (hft.add hgt) hright (Eventually.of_forall hbound)⟩

end CriticalCollapse.MgEndB
