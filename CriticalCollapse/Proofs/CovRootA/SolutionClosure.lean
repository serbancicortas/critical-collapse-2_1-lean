module

public import CriticalCollapse.Proofs.CovRootA.GlobalJets
public import CriticalCollapse.Proofs.CovRootA.DerivedAssembly

@[expose] public section

namespace CriticalCollapse.CovRootA

open Set B0 B0x287 Elem
open scoped ContDiff

/-- Graph node COV-RESTRICT-DERIVED: both
REG41 clauses follow from the already selected global SOL fields. The extension
witnesses are exactly those fields, with no separate REG41 selection premise. -/
theorem covRestrictDerived_reg41_fromSolution {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn V0 : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (huIn : uIn < 0) (hV0 : 0 < V0)
    (hP1 : |uIn| < b0K n Λ ^ (-(1 / (b0c n ^ 2 + 1))))
    (hSOL : IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 r φ) :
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
        ContDiffOn ℝ 3 Ω2' (Icc uIn uEnd ×ˢ Icc V1 0)) := by
  have hP1' := (b0Par_P1 n hn hΛ huIn).2 hP1
  have hR : toUV n '' regionII n Λ uIn ⊆ b0P n uIn V0 := by
    intro p hp
    rw [← regions_union_eq_P (by omega) hΛ hP1' hV0]
    exact Or.inl (image_mono subset_union_right hp)
  have hC : coneC0minus uIn ⊆ b0P n uIn V0 := by
    intro p hp
    exact ⟨hp.1, hp.2.1, by rw [hp.2.2]; exact (b0Vchart_neg hp.2.1).le,
      by rw [hp.2.2]; exact hV0.le⟩
  have hRC := union_subset hR hC
  have hD := hSOL.2.1
  have hQR := (s1Region_domain hn (uIn := uIn) hΛ).unique
  have hΩ := hSOL.2.2.1
  have hr := hSOL.2.2.2.1
  have hφ := hSOL.2.2.2.2.1
  have hl : ContDiffOn ℝ 3 (fun p => Real.log (Ω2 p)) (b0P n uIn V0) :=
    hΩ.log (fun p hp => (hSOL.2.2.2.2.2.1 p hp).ne')
  refine ⟨⟨reg41WordExtensions_of_commonDomain hR hC hD hQR hφ,
    reg41WordExtensions_of_commonDomain hR hC hD hQR hl,
    reg41WordExtensions_of_commonDomain hR hC hD hQR hr⟩,
    Ω2, r, φ, (fun _ _ => rfl), (fun _ _ => rfl), (fun _ _ => rfl),
    hΩ.continuousOn.mono hRC, hr.continuousOn.mono hRC,
    hφ.continuousOn.mono hRC, fun p hp => hSOL.2.2.2.2.2.1 p (hC hp), ?_⟩
  intro uEnd huEnd V1 hV1
  have hrect : Icc uIn uEnd ×ˢ Icc V1 0 ⊆ b0P n uIn V0 := by
    intro p hp
    rcases lt_or_eq_of_le hp.2.2 with hneg | hzero
    · exact hR (product_subset_regionII (by omega) hΛ huEnd hV1
        ⟨hp.1, hp.2.1, hneg⟩)
    · exact hC ⟨hp.1.1, hp.1.2.trans_lt huEnd, hzero⟩
  exact ⟨hφ.mono hrect, hl.mono hrect, hr.mono hrect, hΩ.mono hrect⟩


/-- Graph node COV-RESTRICT-DERIVED: the complete
JET equality conclusion follows from restricting one selected SOL field to the
two closed sides. No jet matching hypothesis is required. -/
theorem covRestrictDerived_jet_fromSolution {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn V0 : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (huIn : uIn < 0) (hV0 : 0 < V0)
    (hP1 : |uIn| < b0K n Λ ^ (-(1 / (b0c n ^ 2 + 1))))
    (hSOL : IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 r φ) :
    ∀ u ∈ Ico uIn 0,
      Ω2 (u, 0) = Ω2 (u, 0) ∧ r (u, 0) = r (u, 0) ∧
      φ (u, 0) = φ (u, 0) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        (partialV (regionExt uIn V0))^[j] φ (u, 0) =
          (partialV (toUV n '' regionII n Λ uIn ∪ coneC0minus uIn))^[j] φ (u, 0) ∧
        (partialV (regionExt uIn V0))^[j] (fun p => Real.log (Ω2 p)) (u, 0) =
          (partialV (toUV n '' regionII n Λ uIn ∪ coneC0minus uIn))^[j]
            (fun p => Real.log (Ω2 p)) (u, 0)) ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ 4 →
        (partialV (regionExt uIn V0))^[i] r (u, 0) =
          (partialV (toUV n '' regionII n Λ uIn ∪ coneC0minus uIn))^[i] r (u, 0) := by
  have hP1' := (b0Par_P1 n hn hΛ huIn).2 hP1
  have hR : toUV n '' regionII n Λ uIn ⊆ b0P n uIn V0 := by
    intro p hp
    rw [← regions_union_eq_P (by omega) hΛ hP1' hV0]
    exact Or.inl (image_mono subset_union_right hp)
  have hC : coneC0minus uIn ⊆ b0P n uIn V0 := by
    intro p hp
    exact ⟨hp.1, hp.2.1, by rw [hp.2.2]; exact (b0Vchart_neg hp.2.1).le,
      by rw [hp.2.2]; exact hV0.le⟩
  have hI := union_subset hR hC
  have hE : regionExt uIn V0 ⊆ b0P n uIn V0 := fun p hp =>
    ⟨hp.1, hp.2.1, (b0Vchart_neg hp.2.1).le.trans hp.2.2.1, hp.2.2.2⟩
  have hD := hSOL.2.1
  have hQI := uniqueDiffOn_regionIIClosure hn (uIn := uIn) hΛ
  have hQE := uniqueDiffOn_regionExt (uIn := uIn) hV0
  have hl : ContDiffOn ℝ 3 (fun p => Real.log (Ω2 p)) (b0P n uIn V0) :=
    hSOL.2.2.1.log (fun p hp => (hSOL.2.2.2.2.2.1 p hp).ne')
  intro u hu
  have hpE : (u, 0) ∈ regionExt uIn V0 := ⟨hu.1, hu.2, le_rfl, hV0.le⟩
  have hpI : (u, 0) ∈ toUV n '' regionII n Λ uIn ∪ coneC0minus uIn :=
    Or.inr ⟨hu.1, hu.2, rfl⟩
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · intro j _ hj
    exact ⟨iteratePartialV_eq_of_commonDomain hE hI hD hQE hQI
      hSOL.2.2.2.2.1 hj hpE hpI,
      iteratePartialV_eq_of_commonDomain hE hI hD hQE hQI hl hj hpE hpI⟩
  · intro i _ hi
    exact iteratePartialV_eq_of_commonDomain hE hI hD hQE hQI
      hSOL.2.2.2.1 hi hpE hpI

end CriticalCollapse.CovRootA
