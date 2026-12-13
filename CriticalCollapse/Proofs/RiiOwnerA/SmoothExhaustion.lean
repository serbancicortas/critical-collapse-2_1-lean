module

public import Mathlib
public import CriticalCollapse.Section3.RegionI
public import CriticalCollapse.Section4.RegionII

@[expose] public section

namespace CriticalCollapse.RiiOwnerA

open Set Filter Topology
open scoped ContDiff

/-- Graph node RII-SM (RII-MAIN-GAPS §6.4–6.5): identifying finite-order
solutions on closed cutoffs gives smoothness on the entire source domain,
including its relative boundary. The cutoff family is fixed before the order;
constructing and identifying its finite-order solutions remains an obligation. -/
theorem riiSm_of_identified_cut_solutions {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hD : ∀ p ∈ D, p.2 < 0)
    (hcuts : ∀ s : ℝ, s < 0 → ∀ k : ℕ, 2 ≤ k →
      ∃ Ωk rk φk : ℝ × ℝ → ℝ,
        ContDiffOn ℝ k Ωk (D ∩ {q | q.2 ≤ s}) ∧
        ContDiffOn ℝ (k + 1 : ℕ) rk (D ∩ {q | q.2 ≤ s}) ∧
        ContDiffOn ℝ k φk (D ∩ {q | q.2 ≤ s}) ∧
        EqOn Ω2 Ωk (D ∩ {q | q.2 ≤ s}) ∧
        EqOn r rk (D ∩ {q | q.2 ≤ s}) ∧
        EqOn φ φk (D ∩ {q | q.2 ≤ s})) :
    ContDiffOn ℝ ∞ Ω2 D ∧ ContDiffOn ℝ ∞ r D ∧ ContDiffOn ℝ ∞ φ D := by
  have hfinite (k : ℕ) (hk : 2 ≤ k) :
      ContDiffOn ℝ k Ω2 D ∧ ContDiffOn ℝ (k + 1 : ℕ) r D ∧ ContDiffOn ℝ k φ D := by
    have hlocal (p : ℝ × ℝ) (hp : p ∈ D) :
        ContDiffWithinAt ℝ k Ω2 D p ∧
        ContDiffWithinAt ℝ (k + 1 : ℕ) r D p ∧ ContDiffWithinAt ℝ k φ D p := by
      obtain ⟨s, hps, hs⟩ := exists_between (hD p hp)
      obtain ⟨Ωk, rk, φk, hΩ, hr, hφ, heΩ, her, heφ⟩ := hcuts s hs k hk
      let S := D ∩ {q : ℝ × ℝ | q.2 < s}
      have hpS : p ∈ S := ⟨hp, hps⟩
      have hsub : S ⊆ D ∩ {q : ℝ × ℝ | q.2 ≤ s} := fun q h => ⟨h.1, (show q.2 < s from h.2).le⟩
      have hset : S =ᶠ[𝓝 p] D := by
        filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hps] with q hq
        exact propext ⟨fun h => h.1, fun h => ⟨h, hq⟩⟩
      exact ⟨(((hΩ.mono hsub) p hpS).congr_of_mem (heΩ.mono hsub) hpS).congr_set hset,
        (((hr.mono hsub) p hpS).congr_of_mem (her.mono hsub) hpS).congr_set hset,
        (((hφ.mono hsub) p hpS).congr_of_mem (heφ.mono hsub) hpS).congr_set hset⟩
    exact ⟨fun p hp => (hlocal p hp).1, fun p hp => (hlocal p hp).2.1,
      fun p hp => (hlocal p hp).2.2⟩
  have hle (k : ℕ) : (k : WithTop ℕ∞) ≤ ((max k 2 : ℕ) : WithTop ℕ∞) := by
    exact_mod_cast (le_max_left k 2)
  have hle' (k : ℕ) : (k : WithTop ℕ∞) ≤ ((max k 2 + 1 : ℕ) : WithTop ℕ∞) := by
    exact_mod_cast (by omega : k ≤ max k 2 + 1)
  exact ⟨contDiffOn_infty.2 fun k => ((hfinite (max k 2) (le_max_right k 2)).1.of_le (hle k)),
    contDiffOn_infty.2 fun k => ((hfinite (max k 2) (le_max_right k 2)).2.1.of_le (hle' k)),
    contDiffOn_infty.2 fun k => ((hfinite (max k 2) (le_max_right k 2)).2.2.of_le (hle k))⟩

end CriticalCollapse.RiiOwnerA
