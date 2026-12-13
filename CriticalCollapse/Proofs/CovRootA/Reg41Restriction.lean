module

public import CriticalCollapse.Proofs.Mono.CovReg
public import CriticalCollapse.Proofs.Reg41b.Unconditional

@[expose] public section

namespace CriticalCollapse.CovRootA

open Set B0

/-- Graph node COV-RESTRICT-DERIVED, B0-REG41
rectangle clause: restrict the same continuous extension witnesses and their
one-sided C3/C4 regularity to the later initial cone. No new extension is selected. -/
theorem covRestrictDerived_reg41_rectangles_of_inputs {n : ℕ}
    {Λ uIn u1 : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ} (hu1 : uIn ≤ u1)
    (hB0REG41 :
      ∃ Ω2' r' φ' : ℝ × ℝ → ℝ,
      EqOn Ω2' Ω2 (toUV n '' regionII n Λ uIn) ∧ EqOn r' r (toUV n '' regionII n Λ uIn) ∧
      EqOn φ' φ (toUV n '' regionII n Λ uIn) ∧
      ContinuousOn Ω2' (toUV n '' regionII n Λ uIn ∪ coneC0minus uIn) ∧
      ContinuousOn r' (toUV n '' regionII n Λ uIn ∪ coneC0minus uIn) ∧
      ContinuousOn φ' (toUV n '' regionII n Λ uIn ∪ coneC0minus uIn) ∧
      (∀ p ∈ coneC0minus uIn, 0 < Ω2' p) ∧
      ∀ uEnd : ℝ, uEnd < 0 → ∀ V1 ∈ Ioo (b0VC n Λ uEnd) 0,
        ContDiffOn ℝ 3 φ' (Icc uIn uEnd ×ˢ Icc V1 0) ∧
        ContDiffOn ℝ 3 (fun p => Real.log (Ω2' p)) (Icc uIn uEnd ×ˢ Icc V1 0) ∧
        ContDiffOn ℝ 4 r' (Icc uIn uEnd ×ˢ Icc V1 0) ∧
        ContDiffOn ℝ 3 Ω2' (Icc uIn uEnd ×ˢ Icc V1 0)) :
    ∃ Ω2' r' φ' : ℝ × ℝ → ℝ,
      EqOn Ω2' Ω2 (toUV n '' regionII n Λ u1) ∧ EqOn r' r (toUV n '' regionII n Λ u1) ∧
      EqOn φ' φ (toUV n '' regionII n Λ u1) ∧
      ContinuousOn Ω2' (toUV n '' regionII n Λ u1 ∪ coneC0minus u1) ∧
      ContinuousOn r' (toUV n '' regionII n Λ u1 ∪ coneC0minus u1) ∧
      ContinuousOn φ' (toUV n '' regionII n Λ u1 ∪ coneC0minus u1) ∧
      (∀ p ∈ coneC0minus u1, 0 < Ω2' p) ∧
      ∀ uEnd : ℝ, uEnd < 0 → ∀ V1 ∈ Ioo (b0VC n Λ uEnd) 0,
        ContDiffOn ℝ 3 φ' (Icc u1 uEnd ×ˢ Icc V1 0) ∧
        ContDiffOn ℝ 3 (fun p => Real.log (Ω2' p)) (Icc u1 uEnd ×ˢ Icc V1 0) ∧
        ContDiffOn ℝ 4 r' (Icc u1 uEnd ×ˢ Icc V1 0) ∧
        ContDiffOn ℝ 3 Ω2' (Icc u1 uEnd ×ˢ Icc V1 0) := by
  obtain ⟨Ω2', r', φ', hΩe, hre, hφe, hΩc, hrc, hφc, hΩp, hrect⟩ := hB0REG41
  have hR : toUV n '' regionII n Λ u1 ⊆ toUV n '' regionII n Λ uIn := by
    apply image_mono
    rw [regionII_restrict hu1]
    exact inter_subset_left
  have hC : coneC0minus u1 ⊆ coneC0minus uIn := by
    rw [coneC0minus_restrict hu1]
    exact inter_subset_left
  have hRC := union_subset_union hR hC
  refine ⟨Ω2', r', φ', hΩe.mono hR, hre.mono hR, hφe.mono hR,
    hΩc.mono hRC, hrc.mono hRC, hφc.mono hRC, fun p hp => hΩp p (hC hp), ?_⟩
  intro uEnd huEnd V1 hV1
  have hsub : Icc u1 uEnd ×ˢ Icc V1 0 ⊆ Icc uIn uEnd ×ˢ Icc V1 0 :=
    fun p hp => ⟨⟨hu1.trans hp.1.1, hp.1.2⟩, hp.2⟩
  obtain ⟨hφ, hl, hr, hΩ⟩ := hrect uEnd huEnd V1 hV1
  exact ⟨hφ.mono hsub, hl.mono hsub, hr.mono hsub, hΩ.mono hsub⟩

end CriticalCollapse.CovRootA
