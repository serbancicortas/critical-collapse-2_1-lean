module

public import CriticalCollapse.Proofs.Mono.CovReg
public import CriticalCollapse.Proofs.Mono.Monotone
public import CriticalCollapse.Proofs.B0in286.B0In31
public import CriticalCollapse.Proofs.R1fu287.Main
public import CriticalCollapse.Proofs.Model2.Restrict

@[expose] public section

namespace CriticalCollapse.CovRootA

open Set B0 Elem
open scoped ContDiff

/-- Graph node COV-RESTRICT-BG, clause (a): the complete
selected B0-IN31 solution restricts with its centre data, all-orders regularity,
normalization, and zero Hawking mass. The standing P1 bound supplies unique
within-domain derivatives at the newly introduced edge. -/
theorem covRestrictBg_in31 {n : ℕ} (hn : 4 ≤ n) {Λ uIn0 u1 : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hΛ : Λ < 0) (hu1 : u1 ∈ Ico uIn0 0)
    (hP1 : b0K n Λ * |uIn0| ^ (b0c n ^ 2 + 1) < 1)
    (hB0IN31 :
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ (B0.regionI n Λ uIn0) Ω r φ) ∧
      ContDiffOn ℝ ∞ Ω (B0.regionI n Λ uIn0) ∧
      ContDiffOn ℝ ∞ r (B0.regionI n Λ uIn0) ∧
      ContDiffOn ℝ ∞ φ (B0.regionI n Λ uIn0) ∧
      HasCenterData (B0.regionI n Λ uIn0) (phiCenterLog (b0c n)) Ω r φ ∧
      (∀ t ∈ Ico uIn0 0, (t,t) ∈ B0.regionI n Λ uIn0) ∧
      ∀ p ∈ B0.regionI n Λ uIn0, p.1 = p.2 →
        partialU (B0.regionI n Λ uIn0) r p = -(1 / 2) ∧
        hawkingMass Λ (B0.regionI n Λ uIn0) Ω r p = 0) :
    (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ (B0.regionI n Λ u1) Ω r φ) ∧
    ContDiffOn ℝ ∞ Ω (B0.regionI n Λ u1) ∧
    ContDiffOn ℝ ∞ r (B0.regionI n Λ u1) ∧
    ContDiffOn ℝ ∞ φ (B0.regionI n Λ u1) ∧
    HasCenterData (B0.regionI n Λ u1) (phiCenterLog (b0c n)) Ω r φ ∧
    (∀ t ∈ Ico u1 0, (t,t) ∈ B0.regionI n Λ u1) ∧
    ∀ p ∈ B0.regionI n Λ u1, p.1 = p.2 →
      partialU (B0.regionI n Λ u1) r p = -(1 / 2) ∧
      hawkingMass Λ (B0.regionI n Λ u1) Ω r p = 0 := by
  have hsub : B0.regionI n Λ u1 ⊆ B0.regionI n Λ uIn0 := by
    rw [B0.regionI_restrict hu1.1]
    exact inter_subset_left
  have habs : |u1| ≤ |uIn0| := by
    rw [abs_of_neg hu1.2, abs_of_neg (hu1.1.trans_lt hu1.2)]
    linarith [hu1.1]
  have hP1' : b0K n Λ * |u1| ^ (b0c n ^ 2 + 1) < 1 :=
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg u1) habs (by positivity))
      (b0K_pos n hΛ).le).trans_lt hP1
  have hcpos := b0Par_c_pos n hn
  have hQ : UniqueDiffOn ℝ (B0.regionI n Λ u1) := by
    rw [B0in286.b0RegionI_eq_regionI hn, Ria279.regionI_eq_regionK
      (by positivity : 0 < b0c n ^ 2)]
    exact Riabc272.riaBc_region_uniqueDiff (sq_nonneg _) (b0K_pos n hΛ) hu1.2 hP1'
  have hrD : DifferentiableOn ℝ r (B0.regionI n Λ uIn0) :=
    hB0IN31.2.2.1.differentiableOn (by simp)
  refine ⟨fun k hk => Model2.isDoubleNullSolution_mono (hB0IN31.1 k hk) hsub hQ,
    hB0IN31.2.1.mono hsub, hB0IN31.2.2.1.mono hsub, hB0IN31.2.2.2.1.mono hsub,
    R1fu287.hasCenterData_mono (hB0IN31.1 2 le_rfl) hB0IN31.2.2.2.2.1 hsub hQ,
    ?_, ?_⟩
  · intro t ht
    exact ⟨ht.1, (hB0IN31.2.2.2.2.2.1 t ⟨hu1.1.trans ht.1, ht.2⟩).2⟩
  · intro p hp he
    have hU := Model2.partialU_subset hsub hQ hp (hrD p (hsub hp))
    have hV := Model2.partialV_subset hsub hQ hp (hrD p (hsub hp))
    obtain ⟨hu, hm⟩ := hB0IN31.2.2.2.2.2.2 p (hsub hp) he
    refine ⟨hU.trans hu, ?_⟩
    simpa only [hawkingMass, hU, hV] using hm

/-- Graph node COV-RESTRICT-DERIVED, paper-gauge
smoothness clause B0-CLASS(a1): restriction retains classical C-infinity up to
the new edge. No ambient derivative is substituted for a within-domain derivative. -/
theorem covRestrictDerived_classA1 {uIn0 u1 : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hu1 : uIn0 ≤ u1)
    (hB0CLASSa1 : ContDiffOn ℝ ∞ Ω (b0D uIn0) ∧
      ContDiffOn ℝ ∞ r (b0D uIn0) ∧ ContDiffOn ℝ ∞ φ (b0D uIn0)) :
    ContDiffOn ℝ ∞ Ω (b0D u1) ∧
      ContDiffOn ℝ ∞ r (b0D u1) ∧ ContDiffOn ℝ ∞ φ (b0D u1) := by
  have hsub : b0D u1 ⊆ b0D uIn0 := by
    rw [b0D_restrict hu1]
    exact inter_subset_left
  exact ⟨hB0CLASSa1.1.mono hsub, hB0CLASSa1.2.1.mono hsub, hB0CLASSa1.2.2.mono hsub⟩

/-- Graph node COV-RESTRICT-DERIVED, full B0-MONO
clause: both inequalities and the integral identity persist on the smaller paper
triangle, with the derivative now taken within that triangle. -/
theorem covRestrictDerived_mono {Λ uIn0 u1 : ℝ} {Ω r : ℝ × ℝ → ℝ}
    (hu1 : u1 ∈ Ico uIn0 0) (hr : ContDiffOn ℝ 2 r (b0D uIn0))
    (hB0MONO : ∀ p ∈ b0D uIn0,
      partialV (b0D uIn0) r p = 1 / 2 + (|Λ| / 2) *
        ∫ u' in p.1..p.2, Ω (u', p.2) * r (u', p.2) ∧
      1 / 2 ≤ partialV (b0D uIn0) r p ∧ (p.2 - p.1) / 2 ≤ r p) :
    ∀ p ∈ b0D u1,
      partialV (b0D u1) r p = 1 / 2 + (|Λ| / 2) *
        ∫ u' in p.1..p.2, Ω (u', p.2) * r (u', p.2) ∧
      1 / 2 ≤ partialV (b0D u1) r p ∧ (p.2 - p.1) / 2 ≤ r p := by
  have hsub : b0D u1 ⊆ b0D uIn0 := by
    rw [b0D_restrict hu1.1]
    exact inter_subset_left
  intro p hp
  rw [Model2.partialV_subset hsub (uniqueDiffOn_b0D hu1.2) hp
    (hr.differentiableOn (by norm_num) p (hsub hp))]
  exact hB0MONO p (hsub hp)

end CriticalCollapse.CovRootA
