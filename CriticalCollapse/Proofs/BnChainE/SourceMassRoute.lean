module

public import CriticalCollapse.Proofs.BnChainE.Routes
public import CriticalCollapse.Proofs.CextO.Forward

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainE

open Set CextO

/-- Graph node BN-04/route-mgapp. Bind MG-APP to its actual Def.6.1 area-radius
datum, its actual outer radius r_bg(u_epsilon,V0), and the actual
sub-cone radius r_bg(u_epsilon,Vsharp_epsilon). Every clause of
MG-APP is retained, including C3 data and the sharp mass inequality.
This is the every-maximal-development conclusion in class C2;
the distinct existence and C3-forward obligations are not asserted. -/
theorem bn04_routeMgapp_source_of_inputs
    {n : ℕ} {Λ V0 : ℝ} {rbg φbg : ℝ × ℝ → ℝ} {Vsharp : ℝ → ℝ}
    (hMGApp : ∃ εMG > 0, ∀ ε ∈ Ioo (0:ℝ) εMG,
      ContDiffOn ℝ 3 (forwardDatum n rbg φbg V0 ε)
        (Icc 0 (rbg (Elem.uEps ε,V0))) ∧
      Elem.dataMass Λ (rbg (Elem.uEps ε,V0)) (forwardDatum n rbg φbg V0 ε)
        (rbg (Elem.uEps ε,V0)) ≤
        1-(7/4:ℝ)/Elem.dataGamma (rbg (Elem.uEps ε,V0))
          (forwardDatum n rbg φbg V0 ε) (rbg (Elem.uEps ε,V0)) ∧
      1-(7/4:ℝ)/Elem.dataGamma (rbg (Elem.uEps ε,V0))
        (forwardDatum n rbg φbg V0 ε) (rbg (Elem.uEps ε,V0)) < 1 ∧
      ∀ (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 2 Λ (rbg (Elem.uEps ε,V0))
          (forwardDatum n rbg φbg V0 ε) D Ω r φ →
          D=domainOfDependence (rbg (Elem.uEps ε,V0))) :
    ∃ εMG > 0, ∀ ε ∈ Ioo (0:ℝ) εMG,
      rbg (Elem.uEps ε,Vsharp ε) ≤ rbg (Elem.uEps ε,V0) →
      ∀ (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 2 Λ (rbg (Elem.uEps ε,V0))
          (forwardDatum n rbg φbg V0 ε) D Ω r φ →
          D=domainOfDependence (rbg (Elem.uEps ε,V0)) ∧
            domainOfDependence (rbg (Elem.uEps ε,Vsharp ε)) ⊆ D := by
  obtain ⟨εMG,hεMG,hMG⟩ := bn04_routeMgapp_of_inputs hMGApp
  exact ⟨εMG,hεMG,fun ε hε hρ D Ω r φ hD => hMG ε hε _ hρ D Ω r φ hD⟩

end CriticalCollapse.BnChainE
