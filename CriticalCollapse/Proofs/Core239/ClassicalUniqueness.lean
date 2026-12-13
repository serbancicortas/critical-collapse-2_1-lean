module

public import CriticalCollapse.Proofs.Core239.GaugeDevelopment
public import CriticalCollapse.Proofs.Core239.GaugeRigidity
public import CriticalCollapse.Proofs.GtCore148.GT19

@[expose] public section
namespace CriticalCollapse.Core239
open Set CentreExt DoubleNull GtCore148 GtMisc

/-- Graph node CTX-VC, unrestricted uniqueness (653, 791): two C² regular-centre solutions in the normalized gauge,
with the same scalar datum as a function of radius, coincide. No
Holder regularity, lower-norm bound, or pinning is imposed on either
competitor. Model developments are compared using landed GT-19,
and centre lapse normalization identifies their inverse gauges. -/
theorem ctxVc_classicalUniqueness {Λ b : ℝ} {ψ : ℝ → ℝ}
    {O₁ O₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hb : 0 < b)
    (hs₁ : IsDoubleNullSolution 2 Λ (centreTriangle 0 b) O₁ r₁ φ₁)
    (hs₂ : IsDoubleNullSolution 2 Λ (centreTriangle 0 b) O₂ r₂ φ₂)
    (hc₁ : HasRegularCentreOn Λ (centreTriangle 0 b) centerLine O₁ r₁)
    (hc₂ : HasRegularCentreOn Λ (centreTriangle 0 b) centerLine O₂ r₂)
    (hN₁ : ∀ t ∈ Icc 0 b, O₁ (t, t) = 1)
    (hN₂ : ∀ t ∈ Icc 0 b, O₂ (t, t) = 1)
    (hd₁ : ∀ v ∈ Icc 0 b, φ₁ (0, v) = ψ (r₁ (0, v)))
    (hd₂ : ∀ v ∈ Icc 0 b, φ₂ (0, v) = ψ (r₂ (0, v))) :
    EqOn r₁ r₂ (centreTriangle 0 b) ∧ EqOn O₁ O₂ (centreTriangle 0 b) ∧
      EqOn φ₁ φ₂ (centreTriangle 0 b) := by
  let h₁ := fun t => 2 * r₁ (0, t)
  let h₂ := fun t => 2 * r₂ (0, t)
  let g₁ := Function.invFunOn h₁ (Icc 0 b)
  let g₂ := Function.invFunOn h₂ (Icc 0 b)
  let D₁ := (fun p : ℝ × ℝ => (h₁ p.1, h₁ p.2)) '' centreTriangle 0 b
  let D₂ := (fun p : ℝ × ℝ => (h₂ p.1, h₂ p.2)) '' centreTriangle 0 b
  let R₁ := fun p : ℝ × ℝ => r₁ (g₁ p.1, g₁ p.2)
  let R₂ := fun p : ℝ × ℝ => r₂ (g₂ p.1, g₂ p.2)
  let P₁ := fun p : ℝ × ℝ => φ₁ (g₁ p.1, g₁ p.2)
  let P₂ := fun p : ℝ × ℝ => φ₂ (g₂ p.1, g₂ p.2)
  let Q₁ := fun p : ℝ × ℝ => O₁ (g₁ p.1, g₁ p.2) /
    (derivWithin h₁ (Icc 0 b) (g₁ p.1) * derivWithin h₁ (Icc 0 b) (g₁ p.2))
  let Q₂ := fun p : ℝ × ℝ => O₂ (g₂ p.1, g₂ p.2) /
    (derivWithin h₂ (Icc 0 b) (g₂ p.1) * derivWithin h₂ (Icc 0 b) (g₂ p.2))
  obtain ⟨_, _, H₁, hz₁, hD₁, _, _, _⟩ := ctxVc_modelGauge hΛ hb hs₁ hc₁
  obtain ⟨_, _, H₂, hz₂, hD₂, _, _, _⟩ := ctxVc_modelGauge hΛ hb hs₂ hc₂
  change IsIncrDiffeoOn 3 h₁ g₁ (Icc 0 b) (h₁ '' Icc 0 b) at H₁
  change IsIncrDiffeoOn 3 h₂ g₂ (Icc 0 b) (h₂ '' Icc 0 b) at H₂
  change h₁ 0 = 0 at hz₁
  change h₂ 0 = 0 at hz₂
  change D₁ = centreTriangle 0 (h₁ b) at hD₁
  change D₂ = centreTriangle 0 (h₂ b) at hD₂
  have hp₁ : 0 < h₁ b := by
    rw [← hz₁]
    exact H₁.strictMonoOn ⟨le_rfl, hb.le⟩ ⟨hb.le, le_rfl⟩ hb
  have hp₂ : 0 < h₂ b := by
    rw [← hz₂]
    exact H₂.strictMonoOn ⟨le_rfl, hb.le⟩ ⟨hb.le, le_rfl⟩ hb
  have him₁ : h₁ '' Icc 0 b = Icc 0 (h₁ b) := by
    simpa only [hz₁] using H₁.contDiffOn.continuousOn.image_Icc_of_monotoneOn hb.le H₁.strictMonoOn.monotoneOn
  have him₂ : h₂ '' Icc 0 b = Icc 0 (h₂ b) := by
    simpa only [hz₂] using H₂.contDiffOn.continuousOn.image_Icc_of_monotoneOn hb.le H₂.strictMonoOn.monotoneOn
  have HH₁ : IsIncrDiffeoOn 3 h₁ g₁ (Icc 0 b) (Icc 0 (h₁ b)) := by rwa [← him₁]
  have HH₂ : IsIncrDiffeoOn 3 h₂ g₂ (Icc 0 b) (Icc 0 (h₂ b)) := by rwa [← him₂]
  have dev₁ : IsDevelopment 2 Λ (h₁ b / 2) ψ D₁ Q₁ R₁ P₁ := ctxVc_modelDevelopment hΛ hb hs₁ hc₁ hd₁
  have dev₂ : IsDevelopment 2 Λ (h₂ b / 2) ψ D₂ Q₂ R₂ P₂ := ctxVc_modelDevelopment hΛ hb hs₂ hc₂ hd₂
  have hcompare : EqOn (fieldTuple Q₁ R₁ P₁) (fieldTuple Q₂ R₂ P₂) (D₁ ∩ D₂) := by
    intro p hp
    have hv₁ := dev₁.2.1 hp.1
    have hv₂ := dev₂.2.1 hp.2
    apply gt19_domainOfDependence dev₁ dev₂ (R := min (h₁ b / 2) (h₂ b / 2)) (fun _ _ => rfl)
    refine ⟨hp, ?_⟩
    change p.2 ≤ 2 * min (h₁ b / 2) (h₂ b / 2)
    rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
    exact le_min hv₁.2.2 hv₂.2.2
  have hmetric : ∀ t ∈ Icc 0 (min (h₁ b) (h₂ b)),
      derivWithin g₁ (Icc 0 (h₁ b)) t ^ 2 = derivWithin g₂ (Icc 0 (h₂ b)) t ^ 2 := by
    intro t ht
    have ht₁ : t ∈ Icc 0 (h₁ b) := ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
    have ht₂ : t ∈ Icc 0 (h₂ b) := ⟨ht.1, ht.2.trans (min_le_right _ _)⟩
    have hmem : (t, t) ∈ D₁ ∩ D₂ := by
      rw [hD₁, hD₂]
      exact ⟨⟨ht.1, le_rfl, ht₁.2⟩, ⟨ht.1, le_rfl, ht₂.2⟩⟩
    have he := congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) (hcompare hmem)
    change Q₁ (t, t) = Q₂ (t, t) at he
    dsimp only [Q₁, Q₂] at he
    rw [hN₁ (g₁ t) (HH₁.mapsTo_inv ht₁), hN₂ (g₂ t) (HH₂.mapsTo_inv ht₂)] at he
    rw [HH₁.derivWithin_inv_eq (by norm_num) ht₁, HH₂.derivWithin_inv_eq (by norm_num) ht₂]
    simpa only [pow_two, mul_inv, one_div] using he
  obtain ⟨hend, _, hsame⟩ := ctxVc_inverseGauge_unique hb hp₁ hp₂ HH₁ HH₂ hz₁ hz₂ rfl rfl hmetric
  have hder : ∀ t ∈ Icc 0 b, derivWithin h₁ (Icc 0 b) t = derivWithin h₂ (Icc 0 b) t := by
    intro t ht
    exact derivWithin_congr hsame (hsame ht)
  have heq : ∀ p ∈ centreTriangle 0 b,
      r₁ p = r₂ p ∧ O₁ p = O₂ p ∧ φ₁ p = φ₂ p := by
    intro p hp
    have ht₁ : p.1 ∈ Icc 0 b := ⟨hp.1, hp.2.1.trans hp.2.2⟩
    have ht₂ : p.2 ∈ Icc 0 b := ⟨hp.1.trans hp.2.1, hp.2.2⟩
    have hmem₁ : (h₁ p.1, h₁ p.2) ∈ D₁ := ⟨p, hp, rfl⟩
    have hmem₂ : (h₁ p.1, h₁ p.2) ∈ D₂ := by
      rw [hsame ht₁, hsame ht₂]
      exact ⟨p, hp, rfl⟩
    have he := hcompare ⟨hmem₁, hmem₂⟩
    have hR := congrArg (fun q : ℝ × ℝ × ℝ => q.1) he
    have hQ := congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) he
    have hP := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) he
    change r₁ (g₁ (h₁ p.1), g₁ (h₁ p.2)) = r₂ (g₂ (h₁ p.1), g₂ (h₁ p.2)) at hR
    change φ₁ (g₁ (h₁ p.1), g₁ (h₁ p.2)) = φ₂ (g₂ (h₁ p.1), g₂ (h₁ p.2)) at hP
    change O₁ (g₁ (h₁ p.1), g₁ (h₁ p.2)) /
        (derivWithin h₁ (Icc 0 b) (g₁ (h₁ p.1)) * derivWithin h₁ (Icc 0 b) (g₁ (h₁ p.2))) =
      O₂ (g₂ (h₁ p.1), g₂ (h₁ p.2)) /
        (derivWithin h₂ (Icc 0 b) (g₂ (h₁ p.1)) * derivWithin h₂ (Icc 0 b) (g₂ (h₁ p.2))) at hQ
    have hi₁ : g₁ (h₁ p.1) = p.1 := H₁.leftInvOn ht₁
    have hi₂ : g₁ (h₁ p.2) = p.2 := H₁.leftInvOn ht₂
    have hj₁ : g₂ (h₁ p.1) = p.1 := by rw [hsame ht₁]; exact H₂.leftInvOn ht₁
    have hj₂ : g₂ (h₁ p.2) = p.2 := by rw [hsame ht₂]; exact H₂.leftInvOn ht₂
    rw [hi₁, hi₂, hj₁, hj₂] at hR hP hQ
    rw [hder p.1 ht₁, hder p.2 ht₂] at hQ
    have hn := mul_ne_zero (H₂.derivWithin_pos (by norm_num) ht₁).ne'
      (H₂.derivWithin_pos (by norm_num) ht₂).ne'
    exact ⟨hR, (div_left_inj' hn).mp hQ, hP⟩
  exact ⟨fun p hp => (heq p hp).1, fun p hp => (heq p hp).2.1, fun p hp => (heq p hp).2.2⟩

end CriticalCollapse.Core239
