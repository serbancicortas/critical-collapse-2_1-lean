module

public import CriticalCollapse.Proofs.BdFam.Families
public import CriticalCollapse.Proofs.Prio7.LocalBondiSeam
public import CriticalCollapse.Proofs.Prio7.CornerPairedSeam

@[expose] public section

namespace CriticalCollapse.Cond

open Set BdFam BdBondi DoubleNull Gt36

private theorem seamFamilies
    {D₁ D₂ : Set (ℝ × ℝ)} {Ω₁ r₁ φ₁ Ω₂ r₂ φ₂ : ℝ × ℝ → ℝ} {p₁ p₂ : ℝ × ℝ}
    (hg : ∀ j ≤ 2, (radial D₁ r₁)^[j] (bondiGamma D₁ Ω₁ r₁) p₁ =
      (radial D₂ r₂)^[j] (bondiGamma D₂ Ω₂ r₂) p₂)
    (hb : ∀ j ≤ 2, (radial D₁ r₁)^[j] (bondiGammabar D₁ r₁) p₁ =
      (radial D₂ r₂)^[j] (bondiGammabar D₂ r₂) p₂)
    (hf : ∀ j ≤ 2, (radial D₁ r₁)^[j] φ₁ p₁ = (radial D₂ r₂)^[j] φ₂ p₂)
    (hν : ∀ j ≤ 1, (radial D₁ r₁)^[j] (partialU D₁ φ₁) p₁ =
      (radial D₂ r₂)^[j] (partialU D₂ φ₂) p₂) :
    (∀ q : KFamily, q.value D₁ Ω₁ r₁ φ₁ p₁ = q.value D₂ Ω₂ r₂ φ₂ p₂) ∧
    bondiGammabar D₁ r₁ p₁ = bondiGammabar D₂ r₂ p₂ ∧
    partialU D₁ φ₁ p₁ = partialU D₂ φ₂ p₂ := by
  refine ⟨?_, hb 0 (by simp), hν 0 (by simp)⟩
  intro q
  cases q with
  | gamma j => exact hg j.val (by omega)
  | gammabar j => exact hb (j.val + 1) (by omega)
  | scalar j => exact hf (j.val + 1) (by omega)
  | radialNull => simpa only [KFamily.value, Function.iterate_one] using hν 1 le_rfl

/-- Bondi family values and the two order-zero fields are intrinsic to
the solution at a seam shared by two uniquely differentiable subdomains. -/
theorem regionIIEpsilonPart2_bondiRestriction
    {E B₁ B₂ : Set (ℝ × ℝ)} {Λ : ℝ} {Ω r φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hs : IsDoubleNullSolution 3 Λ E Ω r φ) (h₁ : B₁ ⊆ E) (h₂ : B₂ ⊆ E)
    (hD₁ : UniqueDiffOn ℝ B₁) (hD₂ : UniqueDiffOn ℝ B₂)
    (hp₁ : p ∈ B₁) (hp₂ : p ∈ B₂) (hv : 0 < partialV E r p) :
    (∀ q : KFamily, q.value B₁ Ω r φ p = q.value B₂ Ω r φ p) ∧
    bondiGammabar B₁ r p = bondiGammabar B₂ r p ∧
    partialU B₁ φ p = partialU B₂ φ p := by
  obtain ⟨hg, hb, hf, hν⟩ := Prio7.rr656_bondiSeamJets hs h₁ h₂ hD₁ hD₂ hp₁ hp₂ hv
  exact seamFamilies hg hb hf hν

/-- The Bondi families, gamma-bar and the incoming scalar partial agree
between outgoing gauges, with the outgoing Jacobian included in the
lapse. The derivatives are the two-dimensional within-set derivatives. -/
theorem regionIIEpsilonPart2_bondiOutgoingGauges
    {E B₁ B₂ D₁ D₂ : Set (ℝ × ℝ)} {I J₁ J₂ K₁ K₂ : Set ℝ}
    {χ₁ χ₁i χ₂ χ₂i : ℝ → ℝ} {Λ : ℝ}
    {Ω r φ Ω₁ r₁ φ₁ Ω₂ r₂ φ₂ : ℝ × ℝ → ℝ}
    (h₁ : B₁ ⊆ E) (h₂ : B₂ ⊆ E)
    (hs : IsDoubleNullSolution 3 Λ E Ω r φ)
    (hD₁ : UniqueDiffOn ℝ B₁) (hD₂ : UniqueDiffOn ℝ B₂)
    (hv : ∀ q ∈ E, 0 < partialV E r q)
    (R₁ : IsNullReparam 4 id id χ₁ χ₁i I I J₁ K₁ B₁ D₁)
    (R₂ : IsNullReparam 4 id id χ₂ χ₂i I I J₂ K₂ B₂ D₂)
    (hr₁ : ∀ q ∈ B₁, r₁ (q.1,χ₁ q.2) = r q)
    (hr₂ : ∀ q ∈ B₂, r₂ (q.1,χ₂ q.2) = r q)
    (hφ₁ : ∀ q ∈ B₁, φ₁ (q.1,χ₁ q.2) = φ q)
    (hφ₂ : ∀ q ∈ B₂, φ₂ (q.1,χ₂ q.2) = φ q)
    (hΩ₁ : ∀ q ∈ B₁, Ω₁ (q.1,χ₁ q.2) = Ω q/(derivWithin id I q.1*derivWithin χ₁ J₁ q.2))
    (hΩ₂ : ∀ q ∈ B₂, Ω₂ (q.1,χ₂ q.2) = Ω q/(derivWithin id I q.1*derivWithin χ₂ J₂ q.2))
    {p : ℝ × ℝ} (hp₁ : p ∈ B₁) (hp₂ : p ∈ B₂) :
    let p₁ := (p.1,χ₁ p.2)
    let p₂ := (p.1,χ₂ p.2)
    (∀ q : KFamily, q.value D₁ Ω₁ r₁ φ₁ p₁ = q.value D₂ Ω₂ r₂ φ₂ p₂) ∧
    bondiGammabar D₁ r₁ p₁ = bondiGammabar D₂ r₂ p₂ ∧
    partialU D₁ φ₁ p₁ = partialU D₂ φ₂ p₂ := by
  obtain ⟨hg, hb, hf, hν⟩ :=
    Prio7.rr656_cornerPairedSeam h₁ h₂ hs hD₁ hD₂ hv R₁ R₂ hr₁ hr₂ hφ₁ hφ₂ hΩ₁ hΩ₂ hp₁ hp₂
  exact seamFamilies hg hb hf hν

end CriticalCollapse.Cond
