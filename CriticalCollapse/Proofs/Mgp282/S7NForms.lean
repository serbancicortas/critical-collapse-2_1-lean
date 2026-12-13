module

public import CriticalCollapse.Proofs.Mgp282.StepB

@[expose] public section
namespace CriticalCollapse.Mgp282
open Set BondiS210

/-- MASS-GAP L275 and L627: the incoming null derivative
`n = ∂_u - (gamma-bar/2)∂_r`, acting on a classical Bondi field. -/
noncomputable def nullDerivative (U : Set (ℝ × ℝ)) (gb f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun q => partialU U f q - gb q / 2 * partialV U f q

/-- Graph node MG-S7-REG (MASS-GAP L354–357 and L473–478): the pointwise
commuted equation B1w and its first null form N1, with their source right
side `F = r^(-1)∂_r(BX)`. These clauses need no radial derivative of nw. -/
theorem mgS7Reg_b1w_n1 {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D P : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ)
    (hf : ContDiffOn ℝ 3 φd (Icc 0 R)) (hP : P ⊆ D)
    (hpast : ∀ p ∈ P, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ P)
    (hv : ∀ q ∈ P, 0 < partialV D r q) (hSU : UniqueDiffOn ℝ (P \ centerLine)) :
    let U := bondiImage D r (P \ centerLine)
    let X := bondiX D r φ (P \ centerLine)
    let w := bondiW D r φ (P \ centerLine)
    let gb := bondiGamBar D r (P \ centerLine)
    ∀ q ∈ U,
      (2 * partialU U (partialV U w) q + q.2⁻¹ * partialU U w q -
        q.2⁻¹ * partialV U (fun p => p.2 * gb p * partialV U w p) q =
        q.2⁻¹ * partialV U (fun p => sourceB U gb p * X p) q) ∧
      (2 * nullDerivative U gb (partialV U w) q + q.2⁻¹ * nullDerivative U gb w q -
        gb q / (2 * q.2) * partialV U w q - partialV U gb q * partialV U w q =
        q.2⁻¹ * partialV U (fun p => sourceB U gb p * X p) q) := by
  dsimp only
  let U := bondiImage D r (P \ centerLine)
  let X := bondiX D r φ (P \ centerLine)
  let w := bondiW D r φ (P \ centerLine)
  let gb := bondiGamBar D r (P \ centerLine)
  have hu := bondiImage_uniqueDiffOn hΛ h hSU hP hpast hv
  obtain ⟨_, _, _, _, _, hwr, _, _, _, hgb, _, _⟩ :=
    mgW3vBondiForms hΛ h hf hP hpast hv hSU
  have hB := (mgPsiRegStepB hΛ h hf hP hpast hv hSU).2.1
  intro q hq
  have hr0 : q.2 ≠ 0 := by
    obtain ⟨p, hp, hq⟩ := hq
    have hz := h.2.2.2.2.2.2.1 p (hP hp.1)
    rw [← hq]
    exact fun h0 => hp.2 (hz.2.mp h0)
  have hb := hB q hq
  constructor
  · have hb' := hb
    field_simp at hb' ⊢
    nlinarith only [hb']
  · rw [radial_flux (hu q hq) (hgb.1 q hq) (hwr.1 q hq)] at hb
    unfold nullDerivative
    field_simp at hb ⊢
    nlinarith only [hb]

end CriticalCollapse.Mgp282
