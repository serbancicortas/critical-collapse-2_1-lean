module

public import CriticalCollapse.Proofs.CovRootA.RestrictedGeometry
public import CriticalCollapse.Proofs.Model2.Restrict
public import CriticalCollapse.Proofs.B0x287.Covering

@[expose] public section

namespace CriticalCollapse.CovRootA

open Set B0 B0x287 Elem

/-- Graph node COV-RESTRICT-DERIVED, full SOL
clause: the same solution and centre data satisfy B0-SOL at the later cone.
The centre Hawking mass and normalization use derivatives within the new domain. -/
theorem covRestrictDerived_sol_of_inputs {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn u1 V0 : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hu1 : u1 ∈ Ico uIn 0) (hV0 : 0 < V0)
    (hB0SOL :
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 r φ ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u, b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω2 r (u, b0VGamma n u) = 0 ∧
        φ (u, b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u, b0VGamma n u) /
          (2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)) = 1 / 2) :
    IsDoubleNullSolution 3 Λ (b0P n u1 V0) Ω2 r φ ∧
    (∀ k : ℕ,
      ContDiffOn ℝ k (paperLapse n Ω2) (b0D u1) ∧
      ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D u1) ∧
      ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D u1)) ∧
    ∀ u ∈ Ico u1 0,
      r (u, b0VGamma n u) = 0 ∧
      hawkingMass Λ (b0P n u1 V0) Ω2 r (u, b0VGamma n u) = 0 ∧
      φ (u, b0VGamma n u) = -b0c n * Real.log (-u) ∧
      partialV (b0P n u1 V0) r (u, b0VGamma n u) /
        (2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)) = 1 / 2 := by
  have hsub : b0P n u1 V0 ⊆ b0P n uIn V0 := by
    rw [b0P_restrict hu1.1]
    exact inter_subset_left
  have hD : b0D u1 ⊆ b0D uIn := by
    rw [b0D_restrict hu1.1]
    exact inter_subset_left
  have hQ := uniqueDiffOn_b0P hn (uIn := u1) hV0
  have hrd : DifferentiableOn ℝ r (b0P n uIn V0) :=
    hB0SOL.1.2.2.2.1.differentiableOn (by norm_num)
  refine ⟨Model2.isDoubleNullSolution_mono hB0SOL.1 hsub hQ,
    fun k => ⟨(hB0SOL.2.1 k).1.mono hD, (hB0SOL.2.1 k).2.1.mono hD,
      (hB0SOL.2.1 k).2.2.mono hD⟩, ?_⟩
  intro u hu
  have hp : (u, b0VGamma n u) ∈ b0P n u1 V0 :=
    ⟨hu.1, hu.2, le_rfl, (b0Vchart_neg (n := n) hu.2).le.trans hV0.le⟩
  have hU := Model2.partialU_subset hsub hQ hp (hrd _ (hsub hp))
  have hV := Model2.partialV_subset hsub hQ hp (hrd _ (hsub hp))
  obtain ⟨hr, hm, hφ, hv⟩ := hB0SOL.2.2 u ⟨hu1.1.trans hu.1, hu.2⟩
  refine ⟨hr, ?_, hφ, ?_⟩
  · simpa only [hawkingMass, hU, hV] using hm
  · simpa only [hV] using hv

end CriticalCollapse.CovRootA
