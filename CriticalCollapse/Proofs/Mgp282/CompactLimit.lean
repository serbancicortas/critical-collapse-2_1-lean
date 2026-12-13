module

public import CriticalCollapse.Proofs.Mgp282.WeakZero
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.TietzeExtension

@[expose] public section
namespace CriticalCollapse.Mgp282
open Set MeasureTheory Filter
open scoped Topology

/-- Graph node MG-PSI-REG#stepE (MASS-GAP L631): compact support and
a uniform bound let the first-order weak functional pass to the limit.
The coefficient needs continuity only on the common compact support. -/
lemma compact_integral_limit {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    {A f : ℝ × ℝ → ℝ} {F : ℕ → ℝ × ℝ → ℝ}
    (hA : ContinuousOn A K) (hF : ∀ n, Continuous (F n))
    (hs : ∀ n, tsupport (F n) ⊆ K) {C : ℝ}
    (hb : ∀ n q, ‖F n q‖ ≤ C)
    (hlim : ∀ q, Tendsto (fun n => F n q) atTop (𝓝 (f q))) :
    Tendsto (fun n => ∫ q, A q * F n q) atTop (𝓝 (∫ q, A q * f q)) := by
  obtain ⟨B,hB⟩ := ContinuousMap.exists_restrict_eq hK.isClosed
    (⟨fun p : K => A p, continuousOn_iff_continuous_domRestrict.mp hA⟩ : C(K,ℝ))
  have heB : EqOn B A K := by
    intro q hq
    exact congrArg (fun G : C(K,ℝ) => G ⟨q,hq⟩) hB
  have heF : ∀ n q, A q * F n q = B q * F n q := by
    intro n q
    by_cases hq : q ∈ K
    · rw [heB hq]
    · have hz : F n q = 0 := image_eq_zero_of_notMem_tsupport (fun ht => hq (hs n ht))
      simp only [hz, mul_zero]
  have hef : ∀ q, A q * f q = B q * f q := by
    intro q
    have hl := (hlim q).const_mul (A q)
    have hr := (hlim q).const_mul (B q)
    exact tendsto_nhds_unique hl (by simpa only [heF] using hr)
  simp_rw [heF, hef]
  let bound := K.indicator (fun q => ‖B q‖ * C)
  have hi : Integrable bound := by
    apply (integrable_indicator_iff hK.measurableSet).mpr
    exact ((B.continuous.norm.continuousOn).mul continuousOn_const).integrableOn_compact hK
  apply tendsto_integral_of_dominated_convergence bound
    (fun n => (B.continuous.mul (hF n)).aestronglyMeasurable) hi
  · intro n
    apply Filter.Eventually.of_forall
    intro q
    by_cases hq : q ∈ K
    · change ‖B q * F n q‖ ≤ bound q
      rw [norm_mul]
      change ‖B q‖ * ‖F n q‖ ≤ K.indicator (fun q => ‖B q‖ * C) q
      rw [indicator_of_mem hq]
      exact mul_le_mul_of_nonneg_left (hb n q) (norm_nonneg _)
    · have hz : F n q = 0 := image_eq_zero_of_notMem_tsupport (fun ht => hq (hs n ht))
      simp [bound, hq, hz]
  · exact Filter.Eventually.of_forall fun q => (hlim q).const_mul (B q)

end CriticalCollapse.Mgp282
