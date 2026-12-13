module

public import CriticalCollapse.Proofs.Gt18Fix.BulkClosure
public import CriticalCollapse.Proofs.Gt18Fix.ZeroEnergy

@[expose] public section

namespace CriticalCollapse.Gt18Fix.Analysis

open Set MeasureTheory DoubleNull Gt18p

/-- Graph node GT-18p#source-L2-gronwall-closure:
zero scalar difference gives zero ambient derivatives, also at the centre and
the new boundary of a smaller triangle. -/
theorem gt18p_scalar_derivatives_zero {Λ d a : ℝ} (ha : 0 < a) (had : a ≤ d)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (H : CentreComparison Λ d Ω₁ Ω₂ r₁ r₂ φ₁ φ₂)
    (hφ : EqOn (delta φ₁ φ₂) (fun _ => 0) (CentreExt.centreTriangle 0 a)) :
    ∀ p ∈ CentreExt.centreTriangle 0 a,
      partialU (CentreExt.centreTriangle 0 d) (delta φ₁ φ₂) p = 0 ∧
      partialV (CentreExt.centreTriangle 0 d) (delta φ₁ φ₂) p = 0 := by
  let D := CentreExt.centreTriangle 0 d
  let Q := CentreExt.centreTriangle 0 a
  have hsub : Q ⊆ D := fun p hp => ⟨hp.1, hp.2.1, hp.2.2.trans had⟩
  have hψ : ContDiffOn ℝ 2 (delta φ₁ φ₂) D := H.left.2.2.2.2.1.sub H.right.2.2.2.2.1
  intro p hp
  have hdif := hψ.differentiableOn (by norm_num) p (hsub hp)
  constructor
  · rw [← Model2.partialU_subset hsub (CentreExt.uniqueDiffOn_centreTriangle ha) hp hdif,
      partialU_congr hφ hp]
    simp [partialU]
  · rw [← Model2.partialV_subset hsub (CentreExt.uniqueDiffOn_centreTriangle ha) hp hdif,
      partialV_congr hφ hp]
    simp [partialV]

/-- Graph node GT-18p#source-L2-gronwall-closure:
a pointwise zero density has zero integral on every smaller past region. -/
lemma past_integral_zero {a s : ℝ} (hs : s ∈ Icc 0 a) {f : ℝ × ℝ → ℝ}
    (hf : EqOn f (fun _ => 0) (CentreExt.centreTriangle 0 a)) :
    (∫ u in 0..s, ∫ v in u..a, f (u, v)) = 0 := by
  have he : (∫ u in 0..s, ∫ v in u..a, f (u, v)) = ∫ u in 0..s, ∫ _v in u..a, (0 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hs.1] at hu
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le (hu.2.trans hs.2)] at hv
    exact hf ⟨hu.1, hv.1, hv.2⟩
  simpa only [intervalIntegral.integral_zero] using he

/-- Graph node GT-18p#source-L2-gronwall-closure:
a zero scalar difference makes all bulk energies and flux suprema zero. -/
theorem gt18p_scalar_energies_zero {Λ d a : ℝ} (hd : 0 < d) (ha : 0 < a) (had : a ≤ d)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (H : CentreComparison Λ d Ω₁ Ω₂ r₁ r₂ φ₁ φ₂)
    (hφ : EqOn (delta φ₁ φ₂) (fun _ => 0) (CentreExt.centreTriangle 0 a)) :
    ∀ s ∈ Icc 0 a,
      scalarBulk (CentreExt.centreTriangle 0 d) r₁ (delta φ₁ φ₂) s a = 0 ∧
      fluxMax (CentreExt.centreTriangle 0 d) r₁ (delta φ₁ φ₂) s a = 0 := by
  let D := CentreExt.centreTriangle 0 d
  let ψ := delta φ₁ φ₂
  have hder := gt18p_scalar_derivatives_zero ha had H hφ
  change ∀ p ∈ CentreExt.centreTriangle 0 a, partialU D ψ p = 0 ∧ partialV D ψ p = 0 at hder
  have hF : ∀ p ∈ CentreExt.centreTriangle 0 a, weightedFlux D r₁ ψ p.1 p.2 = 0 := by
    intro p hp
    unfold weightedFlux
    have hv0 : (∫ y in p.1..p.2, r₁ (p.1, y) * partialV D ψ (p.1, y) ^ 2) = 0 := by
      have he : (∫ y in p.1..p.2, r₁ (p.1, y) * partialV D ψ (p.1, y) ^ 2) = ∫ _y in p.1..p.2, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro y hy
        rw [uIcc_of_le hp.2.1] at hy
        change r₁ (p.1, y) * partialV D ψ (p.1, y) ^ 2 = 0
        rw [(hder (p.1, y) ⟨hp.1, hy.1, hy.2.trans hp.2.2⟩).2]
        ring
      simpa only [intervalIntegral.integral_zero] using he
    have hu0 : (∫ x in 0..p.1, r₁ (x, p.2) * partialU D ψ (x, p.2) ^ 2) = 0 := by
      have he : (∫ x in 0..p.1, r₁ (x, p.2) * partialU D ψ (x, p.2) ^ 2) = ∫ _x in 0..p.1, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le hp.1] at hx
        change r₁ (x, p.2) * partialU D ψ (x, p.2) ^ 2 = 0
        rw [(hder (x, p.2) ⟨hx.1, hx.2.trans hp.2.1, hp.2.2⟩).1]
        ring
      simpa only [intervalIntegral.integral_zero] using he
    rw [hv0, hu0, add_zero]
  intro s hs
  constructor
  · unfold scalarBulk
    apply past_integral_zero hs (f := fun p => r₁ p * (partialU D ψ p ^ 2 + partialV D ψ p ^ 2))
    intro p hp
    change r₁ p * (partialU D ψ p ^ 2 + partialV D ψ p ^ 2) = 0
    rw [(hder p hp).1, (hder p hp).2]
    ring
  · apply le_antisymm
    · apply csSup_le
      · exact ⟨_, ⟨(0, 0), ⟨le_rfl, hs.1, le_rfl, ha.le⟩, rfl⟩⟩
      · rintro r ⟨p, hp, rfl⟩
        exact (hF p (pastTriangle_subset s a hp)).le
    · exact (gt18p_fluxMax_bounds hd H ⟨ha.le, had⟩ hs).1

end CriticalCollapse.Gt18Fix.Analysis
