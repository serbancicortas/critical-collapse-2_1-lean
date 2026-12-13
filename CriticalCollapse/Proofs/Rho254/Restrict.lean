module

public import CriticalCollapse.Proofs.MgRestrict2.Induced

/-!
# GT-CT-MAIN#rho-extension, step 5 (restrict): a development restricted to a smaller full
model triangle, with the datum replaced on the shorter cone

Source: §2.3 step 5 (L.226-L.241): since `v_* ≤ v^E`,
`Δ(0,v_*) ⊂ Δ(0,v^E)`; the equations and RC are pointwise, the within-domain derivatives on the
convex closed triangle are the restrictions of those on the larger one, and the cone data of the
restriction are `ψ(v/2) = φ_d(v/2)` for `v ≤ v_*` because `ψ = φ_d` on `[0, v_*/2]`.
The frozen carrier is `IsDevelopment` (model gauge, closed triangle `Δ(0,v) = D_{v/2}`).
-/

@[expose] public section
namespace CriticalCollapse.Rho254
open Set CentreExt DoubleNull

/-- The closed model triangle `Δ(0,v)` is the domain of dependence of the cone of area-radius
`v/2` (both are `{0 ≤ u ≤ v' ≤ v}`). -/
theorem centreTriangle_eq_domainOfDependence (v : ℝ) :
    centreTriangle 0 v = domainOfDependence (v / 2) := by
  ext p
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, h2, by linarith⟩

/-- Graph node GT-CT-MAIN#rho-extension, step 5: a `C^k` development
of the datum `ψ` whose domain contains the closed model triangle `Δ(0,v)`, `0 < v ≤ 2 r_in`,
restricts to a `C^k` development of `φ_d` on `Δ(0,v)` (outer radius `v/2`) whenever `ψ = φ_d`
on `[0, v/2]`. -/
theorem isDevelopment_restrict_triangle {k : ℕ} {Λ rIn v : ℝ} {ψ φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ rIn ψ D Ω2 r φ) (hv : 0 < v) (hvR : v ≤ 2 * rIn)
    (hD : centreTriangle 0 v ⊆ D) (hdata : EqOn ψ φd (Icc 0 (v / 2))) :
    IsDevelopment k Λ (v / 2) φd (centreTriangle 0 v) Ω2 r φ := by
  have hQ : UniqueDiffOn ℝ (centreTriangle 0 v) := uniqueDiffOn_centreTriangle hv
  obtain ⟨hsol, hreg⟩ := MgRestrict2.solutionAndRegularCentre hdev hD hQ
  have hreg0 := hdev.2.2.2.2.2.2.1
  have hdata0 := hdev.2.2.2.2.2.2.2.2
  have hT := centreTriangle_eq_domainOfDependence v
  refine ⟨by linarith, hT.le, ⟨univ, isOpen_univ, by rw [univ_inter, hT]⟩, ?_, ?_, hsol, ?_, ?_, ?_⟩
  · intro p _ q hq _ _
    rw [hT]; exact hq
  · intro p hp
    exact ⟨hp.1.ge, by rw [hp.1]; exact hp.2.1, by linarith [hp.2.2]⟩
  · intro p hp
    exact hreg0 p (hD hp)
  · intro p hp hc
    exact hreg.2.2 p ⟨hp, hc⟩
  · intro p hp
    have hpR : p ∈ initialCone rIn := ⟨hp.1, hp.2.1, by linarith [hp.2.2]⟩
    obtain ⟨hr, hφ⟩ := hdata0 p hpR
    refine ⟨hr, ?_⟩
    rw [hφ]
    exact hdata ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩

end CriticalCollapse.Rho254
