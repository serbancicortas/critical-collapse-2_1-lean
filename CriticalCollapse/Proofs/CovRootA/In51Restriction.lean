module

public import CriticalCollapse.Proofs.CovRootA.Jets
public import CriticalCollapse.Proofs.B0x287.Covering
public import CriticalCollapse.Proofs.Mono.CovReg

@[expose] public section

namespace CriticalCollapse.CovRootA

open Set B0 B0x287 Elem DoubleNull

/-- Graph node COV-RESTRICT-BG, full clause (c):
the same exterior solution, agreements, and all H1-H13 estimates restrict with the
same C_E. Every derivative is changed to the new within-domain derivative, including
the order-four scalar/lapse mixed jets and order-five radius mixed jets. Those extra
mixed regularities are derived from the equations. -/
theorem covRestrictBg_in51_of_inputs {n : ℕ} {Λ κ C_E uIn u1 V0 : ℝ}
    {Ω2 r φ Ωminus rminus φminus : ℝ × ℝ → ℝ}
    (hu1 : u1 ∈ Ico uIn 0) (hV0 : 0 < V0)
    (hB0RPOS :
      (∀ p ∈ b0P n uIn V0 \ B0x287.gammaP n uIn, 0 < r p) ∧
      ∀ p ∈ regionExt uIn V0,
        r (p.1, 0) ≤ r p ∧ |p.1| / 2 ≤ r (p.1, 0) ∧ 0 < |p.1| / 2)
    (hB0IN51 :
      IsDoubleNullSolution 3 Λ (regionExt uIn V0) Ω2 r φ ∧
      EqOn Ω2 Ωminus (coneC0minus uIn) ∧ EqOn r rminus (coneC0minus uIn) ∧
      EqOn φ φminus (coneC0minus uIn) ∧
      ∀ p ∈ regionExt uIn V0,
        C_E⁻¹ * |Real.log (-p.1)| ≤ |φ p| ∧ |φ p| ≤ C_E * |Real.log (-p.1)| ∧
        C_E⁻¹ * |p.1|⁻¹ ≤ |partialU (regionExt uIn V0) φ p| ∧
        |partialU (regionExt uIn V0) φ p| ≤ C_E * |p.1|⁻¹ ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j] φ) p| ≤
            C_E * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j - 1]
            (partialU (regionExt uIn V0) (partialV (regionExt uIn V0) φ))) p| ≤
              C_E * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1) - 1)) ∧
        |r p + p.1 / 2| ≤ C_E * |p.1| ^ (b0c n ^ 2 + 2) ∧
        |partialU (regionExt uIn V0) r p + 1 / 2| ≤
          C_E * |p.1| ^ (b0c n ^ 2 + 1) ∧
        |partialV (regionExt uIn V0) r p - κ / 2 * |p.1| ^ (b0c n ^ 2 + 2)| ≤
          C_E * |p.1| ^ (b0c n ^ 2 + 2) * |p.1| ^ (2 - b0alpha n) ∧
        (∀ i : ℕ, i ≤ 4 → |((partialV (regionExt uIn V0))^[i] r) p| ≤
          C_E * |p.1| ^ ((i : ℝ) * (b0c n ^ 2 + 1) + 1)) ∧
        |partialU (regionExt uIn V0) r p| ≤ C_E ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ 4 →
          |((partialV (regionExt uIn V0))^[i - 1]
            (partialU (regionExt uIn V0) (partialV (regionExt uIn V0) r))) p| ≤
              C_E * |p.1| ^ ((i : ℝ) * (b0c n ^ 2 + 1))) ∧
        C_E⁻¹ * |p.1| ^ (b0c n ^ 2) ≤ Ω2 p ∧ Ω2 p ≤ C_E * |p.1| ^ (b0c n ^ 2) ∧
        |partialU (regionExt uIn V0) Ω2 p| ≤ C_E * |p.1| ^ (b0c n ^ 2 - 1) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j] (fun q => Real.log (Ω2 q))) p| ≤
            C_E * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j - 1]
            (partialU (regionExt uIn V0)
              (partialV (regionExt uIn V0) (fun q => Real.log (Ω2 q))))) p| ≤
            C_E * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1) - 1))) :

      IsDoubleNullSolution 3 Λ (regionExt u1 V0) Ω2 r φ ∧
      EqOn Ω2 Ωminus (coneC0minus u1) ∧ EqOn r rminus (coneC0minus u1) ∧
      EqOn φ φminus (coneC0minus u1) ∧
      ∀ p ∈ regionExt u1 V0,
        C_E⁻¹ * |Real.log (-p.1)| ≤ |φ p| ∧ |φ p| ≤ C_E * |Real.log (-p.1)| ∧
        C_E⁻¹ * |p.1|⁻¹ ≤ |partialU (regionExt u1 V0) φ p| ∧
        |partialU (regionExt u1 V0) φ p| ≤ C_E * |p.1|⁻¹ ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt u1 V0))^[j] φ) p| ≤
            C_E * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt u1 V0))^[j - 1]
            (partialU (regionExt u1 V0) (partialV (regionExt u1 V0) φ))) p| ≤
              C_E * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1) - 1)) ∧
        |r p + p.1 / 2| ≤ C_E * |p.1| ^ (b0c n ^ 2 + 2) ∧
        |partialU (regionExt u1 V0) r p + 1 / 2| ≤
          C_E * |p.1| ^ (b0c n ^ 2 + 1) ∧
        |partialV (regionExt u1 V0) r p - κ / 2 * |p.1| ^ (b0c n ^ 2 + 2)| ≤
          C_E * |p.1| ^ (b0c n ^ 2 + 2) * |p.1| ^ (2 - b0alpha n) ∧
        (∀ i : ℕ, i ≤ 4 → |((partialV (regionExt u1 V0))^[i] r) p| ≤
          C_E * |p.1| ^ ((i : ℝ) * (b0c n ^ 2 + 1) + 1)) ∧
        |partialU (regionExt u1 V0) r p| ≤ C_E ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ 4 →
          |((partialV (regionExt u1 V0))^[i - 1]
            (partialU (regionExt u1 V0) (partialV (regionExt u1 V0) r))) p| ≤
              C_E * |p.1| ^ ((i : ℝ) * (b0c n ^ 2 + 1))) ∧
        C_E⁻¹ * |p.1| ^ (b0c n ^ 2) ≤ Ω2 p ∧ Ω2 p ≤ C_E * |p.1| ^ (b0c n ^ 2) ∧
        |partialU (regionExt u1 V0) Ω2 p| ≤ C_E * |p.1| ^ (b0c n ^ 2 - 1) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt u1 V0))^[j] (fun q => Real.log (Ω2 q))) p| ≤
            C_E * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt u1 V0))^[j - 1]
            (partialU (regionExt u1 V0)
              (partialV (regionExt u1 V0) (fun q => Real.log (Ω2 q))))) p| ≤
            C_E * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1) - 1)) := by
  have hsub : regionExt u1 V0 ⊆ regionExt uIn V0 := by
    rw [B0.regionExt_restrict hu1.1]
    exact inter_subset_left
  have hcone : coneC0minus u1 ⊆ coneC0minus uIn := by
    rw [coneC0minus_restrict hu1.1]
    exact inter_subset_left
  have hs := hB0IN51.1
  have hD := hs.2.1
  have hQ := uniqueDiffOn_regionExt (uIn := u1) hV0
  have hΩ : ContDiffOn ℝ 3 Ω2 (regionExt uIn V0) := hs.2.2.1
  have hr : ContDiffOn ℝ 4 r (regionExt uIn V0) := hs.2.2.2.1
  have hφ : ContDiffOn ℝ 3 φ (regionExt uIn V0) := hs.2.2.2.2.1
  have hl : ContDiffOn ℝ 3 (fun p => Real.log (Ω2 p)) (regionExt uIn V0) :=
    hΩ.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')
  have hr0 : ∀ p ∈ regionExt uIn V0, r p ≠ 0 := by
    intro p hp
    have hh := hB0RPOS.2 p hp
    exact (hh.2.2.trans_le (hh.2.1.trans hh.1)).ne'
  obtain ⟨hUVφreg, hUVrreg, hUVlreg⟩ := mixedJetRegularity hs hr0
  have hUφ : EqOn (partialU (regionExt u1 V0) φ) (partialU (regionExt uIn V0) φ)
      (regionExt u1 V0) := fun p hp => Model2.partialU_subset hsub hQ hp
        (hφ.differentiableOn (by norm_num) p (hsub hp))
  have hUr : EqOn (partialU (regionExt u1 V0) r) (partialU (regionExt uIn V0) r)
      (regionExt u1 V0) := fun p hp => Model2.partialU_subset hsub hQ hp
        (hr.differentiableOn (by norm_num) p (hsub hp))
  have hUΩ : EqOn (partialU (regionExt u1 V0) Ω2) (partialU (regionExt uIn V0) Ω2)
      (regionExt u1 V0) := fun p hp => Model2.partialU_subset hsub hQ hp
        (hΩ.differentiableOn (by norm_num) p (hsub hp))
  have hVφ : ∀ j : ℕ, j ≤ 3 → EqOn ((partialV (regionExt u1 V0))^[j] φ)
      ((partialV (regionExt uIn V0))^[j] φ) (regionExt u1 V0) :=
    fun j hj => iteratePartialV_subset hsub hD hQ j (hφ.of_le (by exact_mod_cast hj))
  have hVr : ∀ j : ℕ, j ≤ 4 → EqOn ((partialV (regionExt u1 V0))^[j] r)
      ((partialV (regionExt uIn V0))^[j] r) (regionExt u1 V0) :=
    fun j hj => iteratePartialV_subset hsub hD hQ j (hr.of_le (by exact_mod_cast hj))
  have hVl : ∀ j : ℕ, j ≤ 3 → EqOn
      ((partialV (regionExt u1 V0))^[j] (fun p => Real.log (Ω2 p)))
      ((partialV (regionExt uIn V0))^[j] (fun p => Real.log (Ω2 p))) (regionExt u1 V0) :=
    fun j hj => iteratePartialV_subset hsub hD hQ j (hl.of_le (by exact_mod_cast hj))
  have hUVφ : ∀ j : ℕ, j ≤ 2 → EqOn
      ((partialV (regionExt u1 V0))^[j] (partialU (regionExt u1 V0) (partialV (regionExt u1 V0) φ)))
      ((partialV (regionExt uIn V0))^[j] (partialU (regionExt uIn V0) (partialV (regionExt uIn V0) φ)))
      (regionExt u1 V0) := fun j hj => mixedIteratePartialV_subset hsub hD hQ j
        (hφ.of_le (by norm_num)) (hUVφreg.of_le (by exact_mod_cast hj))
  have hUVr : ∀ j : ℕ, j ≤ 3 → EqOn
      ((partialV (regionExt u1 V0))^[j] (partialU (regionExt u1 V0) (partialV (regionExt u1 V0) r)))
      ((partialV (regionExt uIn V0))^[j] (partialU (regionExt uIn V0) (partialV (regionExt uIn V0) r)))
      (regionExt u1 V0) := fun j hj => mixedIteratePartialV_subset hsub hD hQ j
        (hr.of_le (by norm_num)) (hUVrreg.of_le (by exact_mod_cast hj))
  have hUVl : ∀ j : ℕ, j ≤ 2 → EqOn
      ((partialV (regionExt u1 V0))^[j]
        (partialU (regionExt u1 V0) (partialV (regionExt u1 V0) (fun p => Real.log (Ω2 p)))))
      ((partialV (regionExt uIn V0))^[j]
        (partialU (regionExt uIn V0) (partialV (regionExt uIn V0) (fun p => Real.log (Ω2 p)))))
      (regionExt u1 V0) := fun j hj => mixedIteratePartialV_subset hsub hD hQ j
        (hl.of_le (by norm_num)) (hUVlreg.of_le (by exact_mod_cast hj))
  refine ⟨Model2.isDoubleNullSolution_mono hs hsub hQ,
    hB0IN51.2.1.mono hcone, hB0IN51.2.2.1.mono hcone,
    hB0IN51.2.2.2.1.mono hcone, ?_⟩
  intro p hp
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ :=
    hB0IN51.2.2.2.2 p (hsub hp)
  refine ⟨h1, h2, ?_, ?_, ?_, ?_, h7, ?_, ?_, ?_, ?_, ?_, h13, h14, ?_, ?_, ?_⟩
  · rw [hUφ hp]; exact h3
  · rw [hUφ hp]; exact h4
  · intro j hj1 hj3
    rw [hVφ j hj3 hp]; exact h5 j hj1 hj3
  · intro j hj1 hj3
    rw [hUVφ (j - 1) (by omega) hp]; exact h6 j hj1 hj3
  · rw [hUr hp]; exact h8
  · have hh := hVr 1 (by norm_num) hp
    simp only [Function.iterate_one] at hh
    rw [hh]; exact h9
  · intro j hj
    rw [hVr j hj hp]; exact h10 j hj
  · rw [hUr hp]; exact h11
  · intro j hj1 hj4
    rw [hUVr (j - 1) (by omega) hp]; exact h12 j hj1 hj4
  · rw [hUΩ hp]; exact h15
  · intro j hj1 hj3
    rw [hVl j hj3 hp]; exact h16 j hj1 hj3
  · intro j hj1 hj3
    rw [hUVl (j - 1) (by omega) hp]; exact h17 j hj1 hj3

end CriticalCollapse.CovRootA
