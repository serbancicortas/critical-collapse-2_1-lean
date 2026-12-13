module

public import CriticalCollapse.Proofs.B0x287.S1
public import CriticalCollapse.Proofs.CovRootA.Jets
public import CriticalCollapse.Proofs.Mono.CovReg

@[expose] public section

namespace CriticalCollapse.CovRootA

open Set B0

/-- Graph node COV-RESTRICT-DERIVED, geometry at
the ingoing cone: Region II together with C0minus has unique within-domain
derivatives, including at its newly introduced initial corner. -/
theorem uniqueDiffOn_regionIIClosure {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn : ℝ} (hΛ : Λ < 0) :
    UniqueDiffOn ℝ (toUV n '' regionII n Λ uIn ∪ coneC0minus uIn) := by
  intro p hp
  rcases hp with hp | hp
  · exact ((B0x287.s1Region_domain hn hΛ).unique p hp).mono subset_union_left
  · let b := p.1 / 2
    have hpb : p.1 < b := by dsimp [b]; linarith [hp.2.1]
    have hb : b < 0 := by dsimp [b]; linarith [hp.2.1]
    have hc : b0VC n Λ b < 0 := b0Vchart_neg (b0vC_neg n hΛ hb)
    obtain ⟨a, hca, ha⟩ := exists_between hc
    have hQ : UniqueDiffOn ℝ (Icc uIn b ×ˢ Icc a 0) :=
      (uniqueDiffOn_Icc (hp.1.trans_lt hpb)).prod (uniqueDiffOn_Icc ha)
    have hpQ : p ∈ Icc uIn b ×ˢ Icc a 0 := by
      exact ⟨⟨hp.1, hpb.le⟩, by rw [hp.2.2]; exact ⟨ha.le, le_rfl⟩⟩
    apply (hQ p hpQ).mono
    intro q hq
    rcases lt_or_eq_of_le hq.2.2 with hlt | heq
    · exact Or.inl (product_subset_regionII (by omega) hΛ hb ⟨hca, ha⟩
        ⟨hq.1, hq.2.1, hlt⟩)
    · exact Or.inr ⟨hq.1.1, hq.1.2.trans_lt hb, heq⟩

/-- Graph node COV-RESTRICT-DERIVED, full JET
clause under its source regularity: all field values and transverse jets continue
to agree at the smaller cone. The original comparison uses the full B0-JET
conclusion, and both sides use their own restricted within-domain derivatives. -/
theorem covRestrictDerived_jet_of_inputs {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn u1 V0 : ℝ} {Ω r φ Ωminus rminus φminus : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hu1 : u1 ∈ Ico uIn 0) (hV0 : 0 < V0)
    (hInterior : ContDiffOn ℝ 3 Ωminus
        (toUV n '' regionII n Λ uIn ∪ coneC0minus uIn) ∧
      ContDiffOn ℝ 4 rminus (toUV n '' regionII n Λ uIn ∪ coneC0minus uIn) ∧
      ContDiffOn ℝ 3 φminus (toUV n '' regionII n Λ uIn ∪ coneC0minus uIn) ∧
      ∀ p ∈ toUV n '' regionII n Λ uIn ∪ coneC0minus uIn, 0 < Ωminus p)
    (hExterior : IsDoubleNullSolution 3 Λ (regionExt uIn V0) Ω r φ)
    (hB0JET : ∀ u ∈ Ico uIn 0,
      Ω (u, 0) = Ωminus (u, 0) ∧ r (u, 0) = rminus (u, 0) ∧
      φ (u, 0) = φminus (u, 0) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        (partialV (regionExt uIn V0))^[j] φ (u, 0) =
          (partialV (toUV n '' regionII n Λ uIn ∪ coneC0minus uIn))^[j] φminus (u, 0) ∧
        (partialV (regionExt uIn V0))^[j] (fun p => Real.log (Ω p)) (u, 0) =
          (partialV (toUV n '' regionII n Λ uIn ∪ coneC0minus uIn))^[j]
            (fun p => Real.log (Ωminus p)) (u, 0)) ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ 4 →
        (partialV (regionExt uIn V0))^[i] r (u, 0) =
          (partialV (toUV n '' regionII n Λ uIn ∪ coneC0minus uIn))^[i] rminus (u, 0)) :
    ∀ u ∈ Ico u1 0,
      Ω (u, 0) = Ωminus (u, 0) ∧ r (u, 0) = rminus (u, 0) ∧
      φ (u, 0) = φminus (u, 0) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        (partialV (regionExt u1 V0))^[j] φ (u, 0) =
          (partialV (toUV n '' regionII n Λ u1 ∪ coneC0minus u1))^[j] φminus (u, 0) ∧
        (partialV (regionExt u1 V0))^[j] (fun p => Real.log (Ω p)) (u, 0) =
          (partialV (toUV n '' regionII n Λ u1 ∪ coneC0minus u1))^[j]
            (fun p => Real.log (Ωminus p)) (u, 0)) ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ 4 →
        (partialV (regionExt u1 V0))^[i] r (u, 0) =
          (partialV (toUV n '' regionII n Λ u1 ∪ coneC0minus u1))^[i] rminus (u, 0) := by
  have hsubE : regionExt u1 V0 ⊆ regionExt uIn V0 :=
    fun p hp => ⟨hu1.1.trans hp.1, hp.2⟩
  have hsubC : coneC0minus u1 ⊆ coneC0minus uIn :=
    fun p hp => ⟨hu1.1.trans hp.1, hp.2⟩
  have hsubR : toUV n '' regionII n Λ u1 ⊆ toUV n '' regionII n Λ uIn := by
    apply image_mono
    rw [regionII_restrict hu1.1]
    exact inter_subset_left
  have hsub := union_subset_union hsubR hsubC
  have hDE := uniqueDiffOn_regionExt (uIn := uIn) hV0
  have hQE := uniqueDiffOn_regionExt (uIn := u1) hV0
  have hDI := uniqueDiffOn_regionIIClosure hn (uIn := uIn) hΛ
  have hQI := uniqueDiffOn_regionIIClosure hn (uIn := u1) hΛ
  have hlogE : ContDiffOn ℝ 3 (fun p => Real.log (Ω p)) (regionExt uIn V0) :=
    hExterior.2.2.1.log (fun p hp => (hExterior.2.2.2.2.2.1 p hp).ne')
  have hlogI : ContDiffOn ℝ 3 (fun p => Real.log (Ωminus p))
      (toUV n '' regionII n Λ uIn ∪ coneC0minus uIn) :=
    hInterior.1.log (fun p hp => (hInterior.2.2.2 p hp).ne')
  intro u hu
  have hpE : (u, 0) ∈ regionExt u1 V0 := ⟨hu.1, hu.2, le_rfl, hV0.le⟩
  have hpI : (u, 0) ∈ toUV n '' regionII n Λ u1 ∪ coneC0minus u1 :=
    Or.inr ⟨hu.1, hu.2, rfl⟩
  obtain ⟨hΩ, hr, hφ, hj, hi⟩ := hB0JET u ⟨hu1.1.trans hu.1, hu.2⟩
  refine ⟨hΩ, hr, hφ, ?_, ?_⟩
  · intro j hj1 hj3
    have hφE := iteratePartialV_subset hsubE hDE hQE j
      (hExterior.2.2.2.2.1.of_le (by exact_mod_cast hj3)) hpE
    have hφI := iteratePartialV_subset hsub hDI hQI j
      (hInterior.2.2.1.of_le (by exact_mod_cast hj3)) hpI
    have hlE := iteratePartialV_subset hsubE hDE hQE j
      (hlogE.of_le (by exact_mod_cast hj3)) hpE
    have hlI := iteratePartialV_subset hsub hDI hQI j
      (hlogI.of_le (by exact_mod_cast hj3)) hpI
    exact ⟨hφE.trans ((hj j hj1 hj3).1.trans hφI.symm),
      hlE.trans ((hj j hj1 hj3).2.trans hlI.symm)⟩
  · intro i hi1 hi4
    have hrE := iteratePartialV_subset hsubE hDE hQE i
      (hExterior.2.2.2.1.of_le (by exact_mod_cast hi4)) hpE
    have hrI := iteratePartialV_subset hsub hDI hQI i
      (hInterior.2.1.of_le (by exact_mod_cast hi4)) hpI
    exact hrE.trans ((hi i hi1 hi4).trans hrI.symm)

end CriticalCollapse.CovRootA
