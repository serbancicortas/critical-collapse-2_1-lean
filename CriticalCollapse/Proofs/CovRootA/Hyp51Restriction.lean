module

public import CriticalCollapse.Proofs.CovRootA.ConeSliceRestriction

@[expose] public section

namespace CriticalCollapse.CovRootA

open Set B0 Elem

/-- Graph nodes COV-RESTRICT-BG(d) and COV-RESTRICT-DERIVED, full HYP51
clause: all
thirteen cone rows and existence of their top mixed slice derivatives restrict
with the same C_H. The source classical regularity comes from REG41. -/
theorem covRestrictDerived_hyp51_of_inputs {n : ℕ} (hn : 4 ≤ n)
    {Λ κ C_H uIn u1 : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hu1 : uIn ≤ u1)
    (hREG41 :
      ContDiffOn ℝ 3 Ω2 (toUV n '' regionII n Λ uIn ∪ coneC0minus uIn) ∧
      ContDiffOn ℝ 4 r (toUV n '' regionII n Λ uIn ∪ coneC0minus uIn) ∧
      ContDiffOn ℝ 3 φ (toUV n '' regionII n Λ uIn ∪ coneC0minus uIn) ∧
      ∀ p ∈ toUV n '' regionII n Λ uIn ∪ coneC0minus uIn, 0 < Ω2 p)
    (hB0HYP51 :
      let D := toUV n '' regionII n Λ uIn ∪ coneC0minus uIn
      let I := Ico uIn 0
      ∀ u ∈ I,
      C_H⁻¹ * |Real.log (-u)| ≤ |φ (u, 0)| ∧
      |φ (u, 0)| ≤ C_H * |Real.log (-u)| ∧
      C_H⁻¹ * |u|⁻¹ ≤ |partialU D φ (u, 0)| ∧
      |partialU D φ (u, 0)| ≤ C_H * |u|⁻¹ ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        |(partialV D)^[j] φ (u, 0)| ≤ C_H * |u| ^ ((j : ℝ) * (b0c n ^ 2 + 1))) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        DifferentiableWithinAt ℝ (fun t => (partialV D)^[j] φ (t, 0)) I u ∧
        |derivWithin (fun t => (partialV D)^[j] φ (t, 0)) I u| ≤
          C_H * |u| ^ ((j : ℝ) * (b0c n ^ 2 + 1) - 1)) ∧
      |r (u, 0) + u / 2| ≤ C_H * |u| ^ (b0c n ^ 2 + 2) ∧
      |partialU D r (u, 0) + 1 / 2| ≤ C_H * |u| ^ (b0c n ^ 2 + 1) ∧
      |partialV D r (u, 0) - κ / 2 * |u| ^ (b0c n ^ 2 + 2)| ≤
        C_H * |u| ^ (b0c n ^ 2 + 2) * |u| ^ (2 - b0alpha n) ∧
      (∀ i : ℕ, i ≤ 4 →
        |(partialV D)^[i] r (u, 0)| ≤ C_H * |u| ^ ((i : ℝ) * (b0c n ^ 2 + 1) + 1)) ∧
      |partialU D r (u, 0)| ≤ C_H ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ 4 →
        DifferentiableWithinAt ℝ (fun t => (partialV D)^[i] r (t, 0)) I u ∧
        |derivWithin (fun t => (partialV D)^[i] r (t, 0)) I u| ≤
          C_H * |u| ^ ((i : ℝ) * (b0c n ^ 2 + 1))) ∧
      C_H⁻¹ * |u| ^ (b0c n ^ 2) ≤ Ω2 (u, 0) ∧
      Ω2 (u, 0) ≤ C_H * |u| ^ (b0c n ^ 2) ∧
      |partialU D Ω2 (u, 0)| ≤ C_H * |u| ^ (b0c n ^ 2 - 1) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        |(partialV D)^[j] (fun p => Real.log (Ω2 p)) (u, 0)| ≤
          C_H * |u| ^ ((j : ℝ) * (b0c n ^ 2 + 1))) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        DifferentiableWithinAt ℝ
          (fun t => (partialV D)^[j] (fun p => Real.log (Ω2 p)) (t, 0)) I u ∧
        |derivWithin (fun t => (partialV D)^[j] (fun p => Real.log (Ω2 p)) (t, 0)) I u| ≤
          C_H * |u| ^ ((j : ℝ) * (b0c n ^ 2 + 1) - 1))) :
    let D := toUV n '' regionII n Λ u1 ∪ coneC0minus u1
    let I := Ico u1 0
    ∀ u ∈ I,
      C_H⁻¹ * |Real.log (-u)| ≤ |φ (u, 0)| ∧
      |φ (u, 0)| ≤ C_H * |Real.log (-u)| ∧
      C_H⁻¹ * |u|⁻¹ ≤ |partialU D φ (u, 0)| ∧
      |partialU D φ (u, 0)| ≤ C_H * |u|⁻¹ ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        |(partialV D)^[j] φ (u, 0)| ≤ C_H * |u| ^ ((j : ℝ) * (b0c n ^ 2 + 1))) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        DifferentiableWithinAt ℝ (fun t => (partialV D)^[j] φ (t, 0)) I u ∧
        |derivWithin (fun t => (partialV D)^[j] φ (t, 0)) I u| ≤
          C_H * |u| ^ ((j : ℝ) * (b0c n ^ 2 + 1) - 1)) ∧
      |r (u, 0) + u / 2| ≤ C_H * |u| ^ (b0c n ^ 2 + 2) ∧
      |partialU D r (u, 0) + 1 / 2| ≤ C_H * |u| ^ (b0c n ^ 2 + 1) ∧
      |partialV D r (u, 0) - κ / 2 * |u| ^ (b0c n ^ 2 + 2)| ≤
        C_H * |u| ^ (b0c n ^ 2 + 2) * |u| ^ (2 - b0alpha n) ∧
      (∀ i : ℕ, i ≤ 4 →
        |(partialV D)^[i] r (u, 0)| ≤ C_H * |u| ^ ((i : ℝ) * (b0c n ^ 2 + 1) + 1)) ∧
      |partialU D r (u, 0)| ≤ C_H ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ 4 →
        DifferentiableWithinAt ℝ (fun t => (partialV D)^[i] r (t, 0)) I u ∧
        |derivWithin (fun t => (partialV D)^[i] r (t, 0)) I u| ≤
          C_H * |u| ^ ((i : ℝ) * (b0c n ^ 2 + 1))) ∧
      C_H⁻¹ * |u| ^ (b0c n ^ 2) ≤ Ω2 (u, 0) ∧
      Ω2 (u, 0) ≤ C_H * |u| ^ (b0c n ^ 2) ∧
      |partialU D Ω2 (u, 0)| ≤ C_H * |u| ^ (b0c n ^ 2 - 1) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        |(partialV D)^[j] (fun p => Real.log (Ω2 p)) (u, 0)| ≤
          C_H * |u| ^ ((j : ℝ) * (b0c n ^ 2 + 1))) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        DifferentiableWithinAt ℝ
          (fun t => (partialV D)^[j] (fun p => Real.log (Ω2 p)) (t, 0)) I u ∧
        |derivWithin (fun t => (partialV D)^[j] (fun p => Real.log (Ω2 p)) (t, 0)) I u| ≤
          C_H * |u| ^ ((j : ℝ) * (b0c n ^ 2 + 1) - 1)) := by
  let D := toUV n '' regionII n Λ uIn ∪ coneC0minus uIn
  let Q := toUV n '' regionII n Λ u1 ∪ coneC0minus u1
  have hR : toUV n '' regionII n Λ u1 ⊆ toUV n '' regionII n Λ uIn := by
    apply image_mono
    rw [regionII_restrict hu1]
    exact inter_subset_left
  have hC : coneC0minus u1 ⊆ coneC0minus uIn := fun p hp =>
    ⟨hu1.trans hp.1, hp.2⟩
  have hsub : Q ⊆ D := union_subset_union hR hC
  have hI : Ico u1 0 ⊆ Ico uIn 0 := fun t ht => ⟨hu1.trans ht.1, ht.2⟩
  have hD := uniqueDiffOn_regionIIClosure hn (uIn := uIn) hΛ
  have hQ := uniqueDiffOn_regionIIClosure hn (uIn := u1) hΛ
  have hl : ContDiffOn ℝ 3 (fun p => Real.log (Ω2 p)) D :=
    hREG41.1.log (fun p hp => (hREG41.2.2.2 p hp).ne')
  have hU : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 3 f D →
      ∀ u ∈ Ico u1 0, partialU Q f (u, 0) = partialU D f (u, 0) := by
    intro f hf u hu
    exact Model2.partialU_subset hsub hQ (Or.inr ⟨hu.1, hu.2, rfl⟩)
      (hf.differentiableOn (by norm_num) _ (Or.inr ⟨hu1.trans hu.1, hu.2, rfl⟩))
  have hV : ∀ {N : ℕ} {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ N f D →
      ∀ j : ℕ, j ≤ N → ∀ u ∈ Ico u1 0,
      (partialV Q)^[j] f (u, 0) = (partialV D)^[j] f (u, 0) := by
    intro N f hf j hj u hu
    exact iteratePartialV_subset hsub hD hQ j (hf.of_le (by exact_mod_cast hj))
      (Or.inr ⟨hu.1, hu.2, rfl⟩)
  have hslice : ∀ {N : ℕ} {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ N f D →
      ∀ j : ℕ, j ≤ N → ∀ u ∈ Ico u1 0,
      DifferentiableWithinAt ℝ (fun t => (partialV D)^[j] f (t, 0)) (Ico uIn 0) u →
      DifferentiableWithinAt ℝ (fun t => (partialV Q)^[j] f (t, 0)) (Ico u1 0) u ∧
      derivWithin (fun t => (partialV Q)^[j] f (t, 0)) (Ico u1 0) u =
        derivWithin (fun t => (partialV D)^[j] f (t, 0)) (Ico uIn 0) u := by
    intro N f hf j hj u hu hd
    have he : EqOn (fun t => (partialV Q)^[j] f (t, 0))
        (fun t => (partialV D)^[j] f (t, 0)) (Ico u1 0) := hV hf j hj
    have hh := (hd.hasDerivWithinAt.mono hI).congr_of_mem he hu
    exact ⟨hh.differentiableWithinAt, hh.derivWithin (uniqueDiffOn_Ico u1 0 u hu)⟩
  dsimp only
  intro u hu
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
    h13, h14, h15, h16, h17⟩ := hB0HYP51 u (hI hu)
  refine ⟨h1, h2, ?_, ?_, ?_, ?_, h7, ?_, ?_, ?_, ?_, ?_, h13, h14, ?_, ?_, ?_⟩
  · rw [hU hREG41.2.2.1 u hu]; exact h3
  · rw [hU hREG41.2.2.1 u hu]; exact h4
  · intro j hj1 hj3
    rw [hV hREG41.2.2.1 j hj3 u hu]; exact h5 j hj1 hj3
  · intro j hj1 hj3
    obtain ⟨hd, he⟩ := hslice hREG41.2.2.1 j hj3 u hu (h6 j hj1 hj3).1
    exact ⟨hd, by rw [he]; exact (h6 j hj1 hj3).2⟩
  · rw [hU (hREG41.2.1.of_le (by norm_num)) u hu]; exact h8
  · have he := hV hREG41.2.1 1 (by norm_num) u hu
    simp only [Function.iterate_one] at he
    rw [he]; exact h9
  · intro i hi4
    rw [hV hREG41.2.1 i hi4 u hu]; exact h10 i hi4
  · rw [hU (hREG41.2.1.of_le (by norm_num)) u hu]; exact h11
  · intro i hi1 hi4
    obtain ⟨hd, he⟩ := hslice hREG41.2.1 i hi4 u hu (h12 i hi1 hi4).1
    exact ⟨hd, by rw [he]; exact (h12 i hi1 hi4).2⟩
  · rw [hU hREG41.1 u hu]; exact h15
  · intro j hj1 hj3
    rw [hV hl j hj3 u hu]; exact h16 j hj1 hj3
  · intro j hj1 hj3
    obtain ⟨hd, he⟩ := hslice hl j hj3 u hu (h17 j hj1 hj3).1
    exact ⟨hd, by rw [he]; exact (h17 j hj1 hj3).2⟩

end CriticalCollapse.CovRootA
