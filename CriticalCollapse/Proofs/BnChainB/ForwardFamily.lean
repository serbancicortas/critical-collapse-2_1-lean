module

public import CriticalCollapse.Proofs.BnChainB.Forward
public import CriticalCollapse.Proofs.LocPos.DataMass

@[expose] public section
namespace CriticalCollapse.BnChainB
open Set CextO

/-- Graph node BN-04 via its MG-APP route (graph BN-04 NOTE). The full positive MG-APP threshold and
all its clauses are retained. The cutoff uses the inverse incoming
chart, hence the actual rho_0(epsilon), rather than identifying the
physical and transformed V-sharp coordinates. Non-vacuity is derived
from the landed theorem. BN-04 is in class C2; the distinct C3-FWD
upgrade is required by BN-12, as the graph expressly records. -/
theorem bn04_of_mgApp
    {n : ℕ} (_hn : 4 ≤ n) {Λ V₀ Vsharp : ℝ}
    {rbg φbg : ℝ × ℝ → ℝ} (hΛ : Λ < 0)
    (hMGApp : ∃ εMG : ℝ, 0 < εMG ∧ ∀ ε ∈ Ioo (0 : ℝ) εMG,
      ContDiffOn ℝ 3 (forwardDatum n rbg φbg V₀ ε) (Icc 0 (forwardRadius rbg V₀ ε)) ∧
      Elem.dataMass Λ (forwardRadius rbg V₀ ε) (forwardDatum n rbg φbg V₀ ε)
        (forwardRadius rbg V₀ ε) ≤
        1-(7/4 : ℝ)/Elem.dataGamma (forwardRadius rbg V₀ ε)
          (forwardDatum n rbg φbg V₀ ε) (forwardRadius rbg V₀ ε) ∧
      1-(7/4 : ℝ)/Elem.dataGamma (forwardRadius rbg V₀ ε)
          (forwardDatum n rbg φbg V₀ ε) (forwardRadius rbg V₀ ε) < 1 ∧
      ∀ (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 2 Λ (forwardRadius rbg V₀ ε)
          (forwardDatum n rbg φbg V₀ ε) D Ω r φ →
          D = domainOfDependence (forwardRadius rbg V₀ ε)) :
    ∃ εMG : ℝ, 0 < εMG ∧ ∀ ε ∈ Ioo (0 : ℝ) εMG, ∀ tildeV : ℝ → ℝ,
      let Vsharpε := Function.invFunOn tildeV (Icc 0 V₀) Vsharp
      let ρ₀ := rbg (Elem.uEps ε,Vsharpε)
      ρ₀ ∈ Ioo (0 : ℝ) (forwardRadius rbg V₀ ε) →
      ∃ Ω r φ : ℝ × ℝ → ℝ,
        IsMaximalDevelopment 2 Λ (forwardRadius rbg V₀ ε)
          (forwardDatum n rbg φbg V₀ ε)
          (domainOfDependence (forwardRadius rbg V₀ ε)) Ω r φ ∧
        IsDevelopment 2 Λ ρ₀ (forwardDatum n rbg φbg V₀ ε)
          (domainOfDependence ρ₀) Ω r φ := by
  obtain ⟨εMG,hεMG,hMG⟩ := hMGApp
  refine ⟨εMG,hεMG,?_⟩
  intro ε hε tildeV Vsharpε ρ₀ hρ
  exact bn04_c2_restriction_of_inputs hΛ hε hρ (fun ε hε =>
    ⟨(hMG ε hε).1,⟨(hMG ε hε).2.1,(hMG ε hε).2.2.1⟩,(hMG ε hε).2.2.2⟩)

/-- Graph node BN-04/route-mgthm,
data-mass application. The physical Hawking-mass hypothesis in the
previous application helper is discharged by landed MG-DATA-MASS.
This helper's scalar datum and mass inequality still require the
complete BN-02/BN-03 source instantiation. -/
theorem bn04_route_mgthm_of_data_mass
    (hMassGap : ∀ (Λ : ℝ), Λ < 0 → ∀ (R : ℝ), 0 < R → ∀ d : ℝ → ℝ,
      ContDiffOn ℝ 3 d (Icc 0 R) →
      ∀ (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 2 Λ R d D Ω r φ → ∀ v₀ ∈ Ioc (0 : ℝ) (2*R),
          hawkingMass Λ D Ω r (0,v₀) < 1 →
          {p ∈ domainOfDependence R | p.2 ≤ v₀} ⊆ D)
    {Λ R ρ : ℝ} {d : ℝ → ℝ} {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hρ : ρ ∈ Ioc (0 : ℝ) R)
    (hd : ContDiffOn ℝ 3 d (Icc 0 R))
    (hmax : IsMaximalDevelopment 2 Λ R d D Ω r φ)
    (hm : Elem.dataMass Λ R d ρ < 1) :
    {p ∈ domainOfDependence R | p.2 ≤ 2*ρ} ⊆ D ∧
      IsDevelopment 2 Λ ρ d (domainOfDependence ρ) Ω r φ := by
  have hmass := (LocPos.mgDataMass hΛ hd hmax.1
    (v := 2*ρ) ⟨by linarith [hρ.1],by linarith [hρ.2]⟩).2.2
  have hphysical : hawkingMass Λ D Ω r (0,2*ρ) < 1 := by
    rw [show (2*ρ)/2=ρ by ring] at hmass
    exact hmass.trans_lt hm
  obtain ⟨hcut,htriangle⟩ := bn04_route_mgthm_application hMassGap hΛ hρ hd hmax hphysical
  refine ⟨hcut,?_⟩
  have ht : CentreExt.centreTriangle 0 (2*ρ) ⊆ D := by
    simpa only [Rho254.centreTriangle_eq_domainOfDependence,
      show (2*ρ)/2=ρ by ring] using htriangle
  have hr := Rho254.isDevelopment_restrict_triangle hmax.1
    (v := 2*ρ) (by linarith [hρ.1]) (by linarith [hρ.2]) ht
    (φd := d) (fun _ _ => rfl)
  simpa only [Rho254.centreTriangle_eq_domainOfDependence,
    show (2*ρ)/2=ρ by ring] using hr

end CriticalCollapse.BnChainB
