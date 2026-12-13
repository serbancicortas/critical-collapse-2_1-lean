module

public import CriticalCollapse.Proofs.Rrx294.CoordinateBounds

@[expose] public section
namespace CriticalCollapse.Rrx294
open Set MeasureTheory

/-- Graph node P:region-ii-epsilon-part-2-proposition#tilde-v-comparability
(arXiv v1 L.2745-2747): uniform positive first-Jacobian bounds integrate to
coordinate comparability on the whole closed negative source interval. -/
theorem rrP_tildeV_comparability {eps a T VEnd V κ1 κ2 : ℝ}
    {gammaTrace : ℝ → ℝ} (hV0 : VEnd ≤ V) (hV1 : V ≤ 0) (hκ1 : 0 ≤ κ1)
    (hF : ContinuousOn (fun s => (2 * T ^ a / gammaTrace s) ^ (eps * (2-eps))) (Icc VEnd 0))
    (hbound : ∀ s ∈ Icc VEnd 0,
      κ1 ≤ (2 * T ^ a / gammaTrace s) ^ (eps * (2-eps)) ∧
      (2 * T ^ a / gammaTrace s) ^ (eps * (2-eps)) ≤ κ2) :
    κ1 * |V| ≤ |tildeV eps a T gammaTrace V| ∧
    |tildeV eps a T gammaTrace V| ≤ κ2 * |V| := by
  let F : ℝ → ℝ := fun s => (2 * T ^ a / gammaTrace s) ^ (eps * (2-eps))
  have hsub : Icc V 0 ⊆ Icc VEnd 0 := fun _ hs => ⟨hV0.trans hs.1, hs.2⟩
  have hInt : IntervalIntegrable F volume V 0 := by
    apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le hV1] using hF.mono hsub
  have hlo := intervalIntegral.integral_mono_on hV1 (intervalIntegrable_const (c := κ1)) hInt
    (fun s hs => (hbound s (hsub hs)).1)
  have hhi := intervalIntegral.integral_mono_on hV1 hInt (intervalIntegrable_const (c := κ2))
    (fun s hs => (hbound s (hsub hs)).2)
  have hnonneg : 0 ≤ ∫ s in V..0, F s :=
    intervalIntegral.integral_nonneg hV1 (fun s hs => hκ1.trans (hbound s (hsub hs)).1)
  have heq : |tildeV eps a T gammaTrace V| = ∫ s in V..0, F s := by
    unfold tildeV
    rw [intervalIntegral.integral_symm, abs_neg, abs_of_nonneg hnonneg]
  rw [heq, abs_of_nonpos hV1]
  simp only [intervalIntegral.integral_const, zero_sub, smul_eq_mul] at hlo hhi
  constructor <;> nlinarith

end CriticalCollapse.Rrx294
