module

public import CriticalCollapse.Proofs.NonColl.LandedBackgroundJetCompatibility
public import CriticalCollapse.Proofs.RiiOwnerA.SmoothFromContinuation

@[expose] public section
namespace CriticalCollapse.RrChainD

open Set B0 B0x287 B0ChainB DoubleNull Elem CentreExt Prio9
open scoped ContDiff

/-- The negative-coordinate background used in STRIP2-CLOSE §4.6 has all
finite paper-chart orders as a consequence of its C³ solution and centre
normalization. The solution in the physical chart is only assumed C³. -/
theorem strip2_finiteBackgroundPaperJets {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn V0 : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (huIn : uIn < 0) (hV0 : 0 < V0)
    (hs : IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω r φ)
    (haxis : ∀ u ∈ Ico uIn 0,
      r (u,b0VGamma n u) = 0 ∧
      hawkingMass Λ (b0P n uIn V0) Ω r (u,b0VGamma n u) = 0 ∧
      φ (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
      partialV (b0P n uIn V0) r (u,b0VGamma n u) /
        (2*(n : ℝ)*|b0VGamma n u|^(2*(n : ℝ)-1)) = 1/2) :
    ∀ k : ℕ, ContDiffOn ℝ k (paperLapse n Ω) (b0D uIn) ∧
      ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
      ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn) := by
  obtain ⟨paper, derivV, mass⟩ := bn06_backgroundChart hn huIn hV0 hs
  have paper2 := GtMisc.gt19_solution_two paper
  have hz (u) (hu : u ∈ Ico uIn 0) : r (toUV n (u,u)) = 0 := (haxis u hu).1
  have hv (u) (hu : u ∈ Ico uIn 0) :
      partialV (b0D uIn) (fun p => r (toUV n p)) (u,u) = 1/2 := by
    rw [derivV (u,u) ⟨hu.1,le_rfl,hu.2⟩]
    exact (haxis u hu).2.2.2
  have lower := B0.b0Mono hΛ (paper.2.2.2.1.of_le (by norm_num))
    paper.2.2.2.2.2.1 (fun p hp => (paper.2.2.2.2.2.2 p hp).2.1) hz hv
  have centre := bn06_backgroundCentreData paper2 hz hv
    (fun s h => by
      rw [mass (s,s) ⟨h.1,le_rfl,h.2⟩]
      exact (haxis s h).2.1)
    (fun s h => (haxis s h).2.2.1)
    (fun p hp => (lower p hp).2.2)
  have smooth := RiiOwnerA.riiSm_of_global_solution hΛ huIn paper2
    (fun p hu huv hv0 => by
      have h := (lower p ⟨hu,huv,hv0⟩).2.2
      linarith)
    (fun t ht ht0 => by
      have hc := centre.2 (t,t) ⟨ht,le_rfl,ht0⟩ rfl
      exact ⟨hz t ⟨ht,ht0⟩,hc.1,hc.2.2.2.2.1,hc.2.1⟩)
  intro k
  have hk : (k : WithTop ℕ∞) ≤ ∞ := by simp
  exact ⟨smooth.1.of_le hk, smooth.2.1.of_le hk, smooth.2.2.of_le hk⟩

end CriticalCollapse.RrChainD
