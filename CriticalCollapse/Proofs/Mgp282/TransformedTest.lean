module

public import CriticalCollapse.Proofs.Mgp282.Adjoint
public import Mathlib.Topology.TietzeExtension

@[expose] public section
namespace CriticalCollapse.Mgp282
open Set

/-- MASS-GAP L632: the inverse-chart test `(ζ/J) ∘ χ⁻¹`, extended
by zero off the chart image. -/
noncomputable def transformedTest (U : Set (ℝ × ℝ))
    (ψ : ℝ × ℝ → ℝ × ℝ) (J ζ : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  U.indicator (fun q => ζ (ψ q) / J (ψ q))

/-- Graph node MG-PSI-REG#stepE (MASS-GAP L632): the inverse-chart
test has compact support in the image domain and is globally C¹.
Smoothness is required only within the two chart domains. -/
lemma transformedTest_regular {V U : Set (ℝ × ℝ)}
    {χ ψ : ℝ × ℝ → ℝ × ℝ} {J ζ : ℝ × ℝ → ℝ}
    (hU : IsOpen U) (hχ : ContinuousOn χ V) (hmχ : MapsTo χ V U)
    (hψ : ContDiffOn ℝ 1 ψ U)
    (hmψ : MapsTo ψ U V) (hr : RightInvOn ψ χ U)
    (hJ : ContDiffOn ℝ 1 J V) (hne : ∀ p ∈ V, J p ≠ 0)
    (hζ : ContDiff ℝ 1 ζ) (hs : HasCompactSupport ζ) (ht : tsupport ζ ⊆ V) :
    ContDiff ℝ 1 (transformedTest U ψ J ζ) ∧
      HasCompactSupport (transformedTest U ψ J ζ) ∧
      tsupport (transformedTest U ψ J ζ) ⊆ U := by
  classical
  let K := χ '' tsupport ζ
  have hK : IsCompact K := hs.isCompact.image_of_continuousOn (hχ.mono ht)
  have hKV : K ⊆ U := by
    rintro q ⟨p,hp,rfl⟩
    exact hmχ (ht hp)
  have hsupp : Function.support (transformedTest U ψ J ζ) ⊆ K := by
    intro q hq
    have hqU : q ∈ U := by
      by_contra hnot
      exact hq (indicator_of_notMem hnot _)
    have hz : ζ (ψ q) ≠ 0 := by
      intro hz
      apply hq
      simp [transformedTest, hqU, hz]
    exact ⟨ψ q, subset_tsupport _ hz, hr hqU⟩
  have hts : tsupport (transformedTest U ψ J ζ) ⊆ K := closure_minimal hsupp hK.isClosed
  have hcd : ContDiffOn ℝ 1 (fun q => ζ (ψ q) / J (ψ q)) U :=
    ((hζ.contDiffOn.div hJ hne).comp hψ hmψ)
  have hall : ContDiff ℝ 1 (transformedTest U ψ J ζ) := by
    rw [contDiff_iff_contDiffAt]
    intro q
    by_cases hq : q ∈ U
    · apply (hcd q hq).contDiffAt (hU.mem_nhds hq) |>.congr_of_eventuallyEq
      filter_upwards [hU.mem_nhds hq] with z hz
      exact indicator_of_mem hz _
    · have hnot : q ∉ tsupport (transformedTest U ψ J ζ) := fun h => hq (hKV (hts h))
      exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hnot)
  exact ⟨hall, hK.of_isClosed_subset (isClosed_tsupport _) hts, hts.trans hKV⟩

/-- Graph node MG-PSI-REG#stepE (MASS-GAP L632): multiplying the
inverse-chart test by the Jacobian recovers the original test exactly. -/
lemma transformedTest_pull {V U : Set (ℝ × ℝ)}
    {χ ψ : ℝ × ℝ → ℝ × ℝ} {J ζ : ℝ × ℝ → ℝ}
    (hm : MapsTo χ V U) (hl : LeftInvOn ψ χ V) (hne : ∀ p ∈ V, J p ≠ 0) :
    ∀ p ∈ V, transformedTest U ψ J ζ (χ p) * J p = ζ p := by
  classical
  intro p hp
  simp only [transformedTest, indicator_of_mem (hm hp), hl hp]
  exact div_mul_cancel₀ _ (hne p hp)

end CriticalCollapse.Mgp282
