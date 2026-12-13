module

public import CriticalCollapse.Model.IsMaximalDevelopment
public import CriticalCollapse.Proofs.Elem.DataMass
public import CriticalCollapse.Proofs.YClass.Basic
public import Mathlib

@[expose] public section

namespace CriticalCollapse.BnChainE

open Set Filter Topology

/-- Graph node BN-04/route-mgapp:
the complete MG-APP conclusion, including C³ data and the precise mass
inequality, implies that every maximal C² development fills the full
triangle and contains the smaller forward triangle. The cone and its
sub-cone radius are fixed source objects. This conditional export does
not assert the separate existence of a maximal development. -/
theorem bn04_routeMgapp_of_inputs
    {Λ : ℝ} {R : ℝ → ℝ} {ψε : ℝ → ℝ → ℝ}
    (hMGApp : ∃ εMG > 0, ∀ ε ∈ Ioo (0 : ℝ) εMG,
      ContDiffOn ℝ 3 (ψε ε) (Icc 0 (R ε)) ∧
      Elem.dataMass Λ (R ε) (ψε ε) (R ε) ≤
        1-(7/4 : ℝ)/Elem.dataGamma (R ε) (ψε ε) (R ε) ∧
      1-(7/4 : ℝ)/Elem.dataGamma (R ε) (ψε ε) (R ε) < 1 ∧
      ∀ (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 2 Λ (R ε) (ψε ε) D Ω r φ →
          D = domainOfDependence (R ε)) :
    ∃ εMG > 0, ∀ ε ∈ Ioo (0 : ℝ) εMG,
      ∀ ρ₀ ≤ R ε,
      ∀ (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 2 Λ (R ε) (ψε ε) D Ω r φ →
          D = domainOfDependence (R ε) ∧ domainOfDependence ρ₀ ⊆ D := by
  obtain ⟨εMG, hεMG, hMG⟩ := hMGApp
  refine ⟨εMG, hεMG, ?_⟩
  intro ε hε ρ₀ hρ₀ D Ω r φ hD
  have he := (hMG ε hε).2.2.2 D Ω r φ hD
  refine ⟨he, ?_⟩
  rw [he]
  intro p hp
  exact ⟨hp.1, hp.2.1, hp.2.2.trans (by linarith)⟩

/-- Graph node BN-19/route-stab ( C-5): restrict the full BND-THM' continuity
export from its explicit positive parameter interval to the family
interval. All proof constants remain inside the predecessor; the
restriction introduces no parameter-uniform estimate. -/
theorem bn19_routeStab_of_inputs
    {rIn ε₁ εFam : ℝ} {d : ℝ → ℝ → ℝ}
    (hBndThmp : ∀ ε₀ ∈ Ioo (0 : ℝ) ε₁,
      Tendsto (fun ε => YClass.ckNorm 2 rIn (d ε-d ε₀))
        (𝓝[Ioo 0 ε₁] ε₀) (𝓝 0))
    (hεFam : εFam ≤ ε₁) :
    ∀ ε₀ ∈ Ioo (0 : ℝ) εFam,
      Tendsto (fun ε => YClass.ckNorm 2 rIn (d ε-d ε₀))
        (𝓝[Ioo 0 εFam] ε₀) (𝓝 0) := by
  intro ε₀ hε₀
  have hsub : Ioo (0 : ℝ) εFam ⊆ Ioo 0 ε₁ :=
    fun _ h => ⟨h.1, h.2.trans_le hεFam⟩
  exact (hBndThmp ε₀ (hsub hε₀)).mono_left (nhdsWithin_mono ε₀ hsub)

end CriticalCollapse.BnChainE
