module

public import CriticalCollapse.Proofs.Mgp282.Calculus
public import CriticalCollapse.Proofs.Mgp282.Geometry

@[expose] public section
namespace CriticalCollapse.Mgp282
open Set BondiS210

/-- Graph node MG-PSI-REG#stepA (MASS-GAP L578–586): on the
Bondi image of a positive past set with unique derivatives, Ψ is C¹ in r
with the source derivative formula, G has its classical product expansion,
H is continuous, gamma-bar and gamma are C², and both radial derivatives
of B exist and are continuous. The result holds on the full off-centre
image, so in particular below the source's terminal time. -/
theorem mgPsiRegStepA {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D P : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ)
    (hf : ContDiffOn ℝ 3 φd (Icc 0 R)) (hP : P ⊆ D)
    (hpast : ∀ p ∈ P, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ P)
    (hv : ∀ q ∈ P, 0 < partialV D r q) (hSU : UniqueDiffOn ℝ (P \ centerLine)) :
    let U := bondiImage D r (P \ centerLine)
    let X := bondiX D r φ (P \ centerLine)
    let w := bondiW D r φ (P \ centerLine)
    let gb := bondiGamBar D r (P \ centerLine)
    let gam := bondiGam D Ω2 r (P \ centerLine)
    (DifferentiableOn ℝ (psi U w) U ∧
      (∀ q ∈ U, partialV U (psi U w) q =
        3 / 2 * q.2 ^ (1 / 2 : ℝ) * partialV U w q +
          q.2 ^ (3 / 2 : ℝ) * partialV U (partialV U w) q) ∧
      ContinuousOn (partialV U (psi U w)) U) ∧
    ((∀ q ∈ U, sourceG U gb X q = Real.sqrt q.2 *
      (partialV U (partialV U (sourceB U gb)) q * X q +
        2 * partialV U (sourceB U gb) q * partialV U X q +
          sourceB U gb q * partialV U (partialV U X) q)) ∧
      ContinuousOn (sourceG U gb X) U) ∧
    ContinuousOn (sourceH Λ U gb gam X w) U ∧
    (ContDiffOn ℝ 2 gb U ∧ ContDiffOn ℝ 2 gam U) ∧
    (DifferentiableOn ℝ (sourceB U gb) U ∧
      DifferentiableOn ℝ (partialV U (sourceB U gb)) U ∧
      ContinuousOn (partialV U (sourceB U gb)) U ∧
      ContinuousOn (partialV U (partialV U (sourceB U gb))) U) := by
  dsimp only
  let U := bondiImage D r (P \ centerLine)
  let X := bondiX D r φ (P \ centerLine)
  let w := bondiW D r φ (P \ centerLine)
  let gb := bondiGamBar D r (P \ centerLine)
  let gam := bondiGam D Ω2 r (P \ centerLine)
  have hu : UniqueDiffOn ℝ U := bondiImage_uniqueDiffOn hΛ h hSU hP hpast hv
  obtain ⟨_, hX, hXr, _, _, hwr, _, _, _, hgb, _, _⟩ :=
    mgW3vBondiForms hΛ h hf hP hpast hv hSU
  have hgeo := mgPsiRegStepA_geometry hΛ h hP hpast hv hSU
  have hp := psi_regular hu hwr.1 hwr.2
  have hB := sourceB_regular hu hgb.2.1 hgb.2.2.1 hgb.2.2.2
  have hG := sourceG_regular hu hB.1 hB.2.1 hB.2.2 hX.1 hXr.1 hXr.2
  have hr : ∀ q ∈ U, q.2 ≠ 0 := by
    rintro _ ⟨p, hp, rfl⟩
    have hz := (h.2.2.2.2.2.2.1 p (hP hp.1)).2
    exact fun h0 => hp.2 (hz.mp h0)
  have hgbr : ContinuousOn (partialV U gb) U :=
    (DoubleNull.contDiffOn_partialV (n := 1) hgeo.1 hu).continuousOn
  exact ⟨⟨hp.1, fun q hq => psi_partialV (hu q hq) (hwr.1 q hq), hp.2⟩,
    hG, sourceH_continuousOn hr hgeo.1.continuousOn hgeo.2.continuousOn
      hX.1.continuousOn hgbr hp.1.continuousOn hp.2 hG.2,
    hgeo, hB.1, hB.2.1, hB.2.1.continuousOn, hB.2.2⟩

end CriticalCollapse.Mgp282
