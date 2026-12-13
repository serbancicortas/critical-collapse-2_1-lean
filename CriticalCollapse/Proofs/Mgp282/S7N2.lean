module

public import CriticalCollapse.Proofs.Mgp282.RadialSchwarz

@[expose] public section
namespace CriticalCollapse.Mgp282
open Set BondiS210

/-- Graph node MG-S7-REG (MASS-GAP L354–357, L477), N2 on interior radial
sections: nw has a classical radial section derivative and the second null
form holds. A section derivative is used because no pure third time scalar
derivative is assumed; the node's boundary extension remains separate. -/
theorem mgS7Reg_n2_interior {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D P : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ)
    (hf : ContDiffOn ℝ 3 φd (Icc 0 R)) (hP : P ⊆ D)
    (hpast : ∀ p ∈ P, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ P)
    (hv : ∀ q ∈ P, 0 < partialV D r q) (hSU : UniqueDiffOn ℝ (P \ centerLine)) :
    let U := bondiImage D r (P \ centerLine)
    let X := bondiX D r φ (P \ centerLine)
    let w := bondiW D r φ (P \ centerLine)
    let gb := bondiGamBar D r (P \ centerLine)
    ∀ q ∈ interior U,
      HasDerivAt (fun t => nullDerivative U gb w (q.1,t))
        (partialU U (partialV U w) q - partialV U gb q / 2 * partialV U w q -
          gb q / 2 * partialV U (partialV U w) q) q.2 ∧
      (2 * deriv (fun t => nullDerivative U gb w (q.1,t)) q.2 +
        q.2⁻¹ * nullDerivative U gb w q - gb q / (2 * q.2) * partialV U w q =
        q.2⁻¹ * partialV U (fun p => sourceB U gb p * X p) q) := by
  dsimp only
  let U := bondiImage D r (P \ centerLine)
  let X := bondiX D r φ (P \ centerLine)
  let w := bondiW D r φ (P \ centerLine)
  let gb := bondiGamBar D r (P \ centerLine)
  obtain ⟨_, _, _, _, hw, hwr, _, _, hwu, hgb, _, _⟩ :=
    mgW3vBondiForms hΛ h hf hP hpast hv hSU
  intro q hq
  have hdu := radial_time_section_schwarz hw.1 hwr.1 hwu hq
  have hgr := hasDerivAt_radial_section (hgb.1 q (interior_subset hq)) hq
  have hwrr := hasDerivAt_radial_section (hwr.1 q (interior_subset hq)) hq
  have hd := hdu.sub ((hgr.div_const 2).mul hwrr)
  have hdn : HasDerivAt (fun t => nullDerivative U gb w (q.1,t))
      (partialU U (partialV U w) q - partialV U gb q / 2 * partialV U w q -
        gb q / 2 * partialV U (partialV U w) q) q.2 := by
    convert! hd using 1
    ring
  refine ⟨hdn, ?_⟩
  rw [hdn.deriv]
  have hn := (mgS7Reg_b1w_n1 hΛ h hf hP hpast hv hSU q (interior_subset hq)).2
  dsimp only [nullDerivative] at hn ⊢
  linarith only [hn]

end CriticalCollapse.Mgp282
