module

public import CriticalCollapse.Proofs.RiiOwnerB.MovingSourceIntegrals

@[expose] public section

namespace CriticalCollapse.RiiOwnerB

open Set Filter Topology

/-- Graph nodes P:main-proposition-region-ii#dV-phi-first-derivatives and
#dV2-phi (arXiv v1 L.1756, L.1740): a continuous majorant vanishing on V=0
extends the matching trace jointly by zero. -/
theorem vanishing_trace_extension_of_majorant {Q : Set (ℝ × ℝ)}
    {f H : ℝ × ℝ → ℝ}
    (hQ : ∀ p ∈ Q, p.2 ≤ 0)
    (hf : ContinuousOn f (Q ∩ {p | p.2 < 0})) (hH : ContinuousOn H Q)
    (hH0 : ∀ p ∈ Q, p.2 = 0 → H p = 0)
    (hbound : ∀ p ∈ Q, p.2 < 0 → |f p| ≤ H p) :
    ∃ F : ℝ × ℝ → ℝ, ContinuousOn F Q ∧
      EqOn F f (Q ∩ {p | p.2 < 0}) ∧ ∀ p ∈ Q, p.2 = 0 → F p = 0 := by
  let F : ℝ × ℝ → ℝ := fun p => if p.2 < 0 then f p else 0
  have hFbound (p : ℝ × ℝ) (hp : p ∈ Q) : |F p| ≤ |H p| := by
    dsimp only [F]
    split_ifs with hV
    · exact (hbound p hp hV).trans (le_abs_self _)
    · simpa only [abs_zero] using (abs_nonneg (H p))
  refine ⟨F, ?_, fun p hp => ite_eq_left hp.2, fun p _ hp => ?_⟩
  · intro p hp
    by_cases hV : p.2 < 0
    · have he : ∀ᶠ q : ℝ × ℝ in 𝓝[Q] p, q.2 < 0 :=
        (continuous_snd.continuousWithinAt (s := Q) (x := p)).eventually (gt_mem_nhds hV)
      have hmem : Q ∩ {p | p.2 < 0} ∈ 𝓝[Q] p := by
        filter_upwards [self_mem_nhdsWithin, he] with q hq hqV using ⟨hq, hqV⟩
      apply ((hf p ⟨hp, hV⟩).mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq
      · filter_upwards [he] with q hq
        exact ite_eq_left hq
      · exact ite_eq_left hV
    · have hp0 : p.2 = 0 := le_antisymm (hQ p hp) (not_lt.mp hV)
      have hFp : F p = 0 := by simp only [F, hV, ite_false]
      rw [ContinuousWithinAt, hFp]
      apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
      apply squeeze_zero' (Eventually.of_forall (fun q => abs_nonneg (F q)))
        (by filter_upwards [self_mem_nhdsWithin] with q hq using hFbound q hq)
      simpa only [hH0 p hp hp0, abs_zero] using (hH p hp).abs.tendsto
  · simp only [F, hp, lt_self_iff_false, ite_false]

/-- Graph nodes P:main-proposition-region-ii#dV-phi-first-derivatives and
#dV2-phi (arXiv v1 L.1756, L.1740): a continuous matching trace bounded by a
positive power of |V| has a joint continuous extension with value zero on
the limiting edge. No regularity at the excluded spacetime vertex is used. -/
theorem vanishing_trace_extension {Q : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    {C s : ℝ} (hC : 0 ≤ C) (hs : 0 < s)
    (hQ : ∀ p ∈ Q, p.2 ≤ 0)
    (hf : ContinuousOn f (Q ∩ {p | p.2 < 0}))
    (hbound : ∀ p ∈ Q, p.2 < 0 → |f p| ≤ C * |p.2| ^ s) :
    ∃ F : ℝ × ℝ → ℝ, ContinuousOn F Q ∧
      EqOn F f (Q ∩ {p | p.2 < 0}) ∧ ∀ p ∈ Q, p.2 = 0 → F p = 0 := by
  let F : ℝ × ℝ → ℝ := fun p => if p.2 < 0 then f p else 0
  have hFbound (p : ℝ × ℝ) (hp : p ∈ Q) : |F p| ≤ C * |p.2| ^ s := by
    dsimp only [F]
    split_ifs with hV
    · exact hbound p hp hV
    · simp only [abs_zero]
      positivity
  refine ⟨F, ?_, fun p hp => ite_eq_left hp.2, fun p _ hp => ?_⟩
  · intro p hp
    by_cases hV : p.2 < 0
    · have he : ∀ᶠ q : ℝ × ℝ in 𝓝[Q] p, q.2 < 0 :=
        (continuous_snd.continuousWithinAt (s := Q) (x := p)).eventually (gt_mem_nhds hV)
      have hmem : Q ∩ {p | p.2 < 0} ∈ 𝓝[Q] p := by
        filter_upwards [self_mem_nhdsWithin, he] with q hq hqV using ⟨hq, hqV⟩
      apply ((hf p ⟨hp, hV⟩).mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq
      · filter_upwards [he] with q hq
        exact ite_eq_left hq
      · exact ite_eq_left hV
    · have hp0 : p.2 = 0 := le_antisymm (hQ p hp) (not_lt.mp hV)
      have hFp : F p = 0 := by simp only [F, hV, ite_false]
      rw [ContinuousWithinAt, hFp]
      apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
      apply squeeze_zero' (Eventually.of_forall (fun q => abs_nonneg (F q)))
        (by filter_upwards [self_mem_nhdsWithin] with q hq using hFbound q hq)
      have hh : Continuous (fun q : ℝ × ℝ => C * |q.2| ^ s) :=
        (((Real.continuous_rpow_const hs.le).comp continuous_snd.abs).const_mul C)
      simpa only [hp0, abs_zero, Real.zero_rpow hs.ne', mul_zero] using
        (hh.continuousAt (x := p)).tendsto.mono_left nhdsWithin_le_nhds
  · simp only [F, hp, lt_self_iff_false, ite_false]

end CriticalCollapse.RiiOwnerB
