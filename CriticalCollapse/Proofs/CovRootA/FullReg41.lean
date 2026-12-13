module

public import CriticalCollapse.Proofs.CovRootA.Reg41Restriction
public import CriticalCollapse.Proofs.CovRootA.WordRestriction
public import CriticalCollapse.Proofs.CovRootA.In41Restriction

@[expose] public section

namespace CriticalCollapse.CovRootA

open Set B0

/-- Graph node COV-RESTRICT-DERIVED, full REG41
clause: all ordered coordinate words and the same selected extension witnesses
restrict together, with classical one-sided regularity on every closed rectangle.
The smooth solution is supplied by the IN41 clause of COV-RESTRICT-BG. -/
theorem covRestrictDerived_reg41_of_inputs {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn u1 : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ} (hΛ : Λ < 0) (hu1 : uIn ≤ u1)
    (hB0IN41a : ∀ k : ℕ, 2 ≤ k →
      IsDoubleNullSolution k Λ (toUV n '' regionII n Λ uIn) Ω2 r φ)
    (hB0REG41 :
      (Reg41WordExtensions (toUV n '' regionII n Λ uIn) (coneC0minus uIn) 3 φ ∧
      Reg41WordExtensions (toUV n '' regionII n Λ uIn) (coneC0minus uIn) 3
        (fun p => Real.log (Ω2 p)) ∧
      Reg41WordExtensions (toUV n '' regionII n Λ uIn) (coneC0minus uIn) 4 r) ∧
      (      ∃ Ω2' r' φ' : ℝ × ℝ → ℝ,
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
        ContDiffOn ℝ 3 Ω2' (Icc uIn uEnd ×ˢ Icc V1 0))) :
    (Reg41WordExtensions (toUV n '' regionII n Λ u1) (coneC0minus u1) 3 φ ∧
    Reg41WordExtensions (toUV n '' regionII n Λ u1) (coneC0minus u1) 3
      (fun p => Real.log (Ω2 p)) ∧
    Reg41WordExtensions (toUV n '' regionII n Λ u1) (coneC0minus u1) 4 r) ∧
    (∃ Ω2' r' φ' : ℝ × ℝ → ℝ,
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
        ContDiffOn ℝ 3 Ω2' (Icc u1 uEnd ×ˢ Icc V1 0)) := by
  have hR : toUV n '' regionII n Λ u1 ⊆ toUV n '' regionII n Λ uIn := by
    apply image_mono
    rw [regionII_restrict hu1]
    exact inter_subset_left
  have hC : coneC0minus u1 ⊆ coneC0minus uIn := fun p hp =>
    ⟨hu1.trans hp.1, hp.2⟩
  have hD := (B0x287.s1Region_domain hn (uIn := uIn) hΛ).unique
  have hQ := (B0x287.s1Region_domain hn (uIn := u1) hΛ).unique
  have hs := hB0IN41a 3 (by norm_num)
  have hl : ContDiffOn ℝ 3 (fun p => Real.log (Ω2 p))
      (toUV n '' regionII n Λ uIn) :=
    hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')
  exact ⟨⟨reg41WordExtensions_subset hR hC hD hQ hs.2.2.2.2.1 hB0REG41.1.1,
    reg41WordExtensions_subset hR hC hD hQ hl hB0REG41.1.2.1,
    reg41WordExtensions_subset hR hC hD hQ hs.2.2.2.1 hB0REG41.1.2.2⟩,
    covRestrictDerived_reg41_rectangles_of_inputs hu1 hB0REG41.2⟩

end CriticalCollapse.CovRootA
