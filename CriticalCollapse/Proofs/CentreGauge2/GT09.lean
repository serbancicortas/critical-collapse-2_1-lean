module

public import CriticalCollapse.Proofs.CentreGauge2.Trapped
public import CriticalCollapse.Proofs.CentreGauge2.Nonnegative

@[expose] public section

namespace CriticalCollapse.CentreGauge2

open Set

/-- Graph node GT-09: the complete trapped
region characterization and future properties, under exactly the development
contract and for every real Λ. For Λ<0 use GT-08; for Λ≥0 all points are regular
and their mass is below one, which proves the same comparisons and exclusions. -/
theorem gt09_trappedRegion
    {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (h : IsDevelopment k Λ R φd D Ω2 r φ)
    :
    (∀ p ∈ D,
      (p ∈ trappedRegion D r ↔ 1 + |Λ| * r p ^ 2 < hawkingMass Λ D Ω2 r p) ∧
      (p ∈ marginalRegion D r ↔ hawkingMass Λ D Ω2 r p = 1 + |Λ| * r p ^ 2) ∧
      (p ∈ regularRegion D r ↔ hawkingMass Λ D Ω2 r p < 1 + |Λ| * r p ^ 2)) ∧
    (∀ p ∈ trappedRegion D r, ∀ q ∈ D, p ≤ q → q ∈ trappedRegion D r) ∧
    (∀ p ∈ marginalRegion D r,
      {q | q ∈ D ∧ p ≤ q} ⊆ trappedRegion D r ∪ marginalRegion D r ∧
      {q | q ∈ D ∧ p ≤ q ∧ p.1 < q.1} ⊆ trappedRegion D r) ∧
    (trappedRegion D r ∪ marginalRegion D r) ∩ centreCausalPast D = ∅ ∧
    D ∩ centerLine ⊆ regularRegion D r := by
  by_cases hΛ : Λ < 0
  · exact gt09_trappedRegion_of_neg h hΛ
  have hn : 0 ≤ Λ := le_of_not_gt hΛ
  have hreg : ∀ p ∈ D, 0 < partialV D r p ∧ hawkingMass Λ D Ω2 r p < 1 := by
    intro p hp
    exact gt09_regular_of_nonneg h hn hp
  have hT : trappedRegion D r = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    exact (not_lt_of_ge (hreg p hp.1).1.le) hp.2
  have hA : marginalRegion D r = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    have hv := (hreg p hp.1).1
    rw [hp.2] at hv
    exact (lt_irrefl 0) hv
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hm : hawkingMass Λ D Ω2 r p < 1 + |Λ| * r p ^ 2 :=
      lt_of_lt_of_le (hreg p hp).2 (by
        have hpos := mul_nonneg (abs_nonneg Λ) (sq_nonneg (r p))
        linarith)
    refine ⟨?_, ?_, ?_⟩
    · rw [hT]
      simp only [mem_empty_iff_false, false_iff]
      exact not_lt.mpr hm.le
    · rw [hA]
      simp only [mem_empty_iff_false, false_iff]
      exact hm.ne
    · exact ⟨fun _ => hm, fun _ => ⟨hp, (hreg p hp).1⟩⟩
  · intro p hp
    rw [hT] at hp
    exact False.elim hp
  · intro p hp
    rw [hA] at hp
    exact False.elim hp
  · simp [hT, hA]
  · intro p hp
    exact ⟨hp.1, (hreg p hp.1).1⟩

end CriticalCollapse.CentreGauge2
