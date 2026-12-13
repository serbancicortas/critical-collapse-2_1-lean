module

public import CriticalCollapse.Proofs.Tsc228.Criterion

@[expose] public section
namespace CriticalCollapse.Tscp231
open Set Filter BpTsc MiscSmall SmallA150
open scoped Topology

/-- Graph node BP-TSCp ("Contrapositive form used for the
background (BP-TSC')"): contrapositive of BP-TSC.  `D` is a maximal `C^3` development
(`IsMaximalDevelopment 3`) with the section's standing `Λ < 0` (L.54, L.63-65; ),
`u_a < u_b ≤ v_1 < v_2 ≤ 2 r_in`, hypotheses (H1)-(H4) of BP-TSC, `Σ := [u_a,u_b) × [v_1,v_2] ⊆ D`
with every point of `Σ` regular (`∂_v r > 0`), and `0 < δ_0 ≤ 1/10` (`δ_0 = relativeWidth`).
Then `η_0 ≤ δ_0` (`η_0 = eta ... ua`, `L = |Λ|`). -/
theorem bpTscp {Λ rIn : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hD : IsMaximalDevelopment 3 Λ rIn φd D Ω2 r φ) (hΛ : Λ < 0)
    {ua ub v1 v2 : ℝ} (hab : ua < ub) (hbv1 : ub ≤ v1) (hv12 : v1 < v2) (hv2 : v2 ≤ 2 * rIn)
    (hH1a : ∀ u ∈ Ico ua ub, (u, v1) ∈ D) (hH1b : (ua, v2) ∈ D)
    (hH2 : Tendsto (fun u => r (u, v1)) (𝓝[<] ub) (𝓝 0))
    (hH3 : ∀ u ∈ Ico ua ub, 1 ≤ hawkingMass Λ D Ω2 r (u, v1))
    (hH4 : ∀ v ∈ Icc v1 v2, 0 < partialV D r (ua, v))
    (_hStripD : Ico ua ub ×ˢ Icc v1 v2 ⊆ D)
    (hreg : ∀ x ∈ Ico ua ub ×ˢ Icc v1 v2, 0 < partialV D r x)
    (hδ : 0 < relativeWidth r ua v1 v2 ∧ relativeWidth r ua v1 v2 ≤ 1 / 10) :
    eta Λ D Ω2 r v1 v2 ua ≤ relativeWidth r ua v1 v2 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨x, hx, hxle⟩, -⟩ := Tsc228.bpTsc hD hΛ hab hbv1 hv12 hv2 hH1a hH1b hH2 hH3 hH4
    ⟨hδ.1, hδ.2, hcon⟩
  exact absurd (hreg x hx.2) (not_lt.mpr hxle)

end CriticalCollapse.Tscp231
