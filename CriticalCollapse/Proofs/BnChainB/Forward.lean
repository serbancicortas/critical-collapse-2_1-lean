module

public import CriticalCollapse.Proofs.CextO.Forward
public import CriticalCollapse.Proofs.Mga268.NonVacuity
public import CriticalCollapse.Proofs.Rho254.Restrict
public import CriticalCollapse.Proofs.Elem.DataMass

@[expose] public section
namespace CriticalCollapse.BnChainB
open Set CextO

/-- Graph node BN-04, the C2 mass-gap restriction step
. The complete MG-APP conclusion,
including its quantitative mass gap, is retained. The actual forward
C_eps datum is used. The C3 upgrade is a separate remaining obligation. -/
theorem bn04_c2_restriction_of_inputs {n : ℕ} {Λ V₀ Vsharp εMG ε : ℝ}
    {rbg φbg : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hε : ε ∈ Ioo (0 : ℝ) εMG)
    (hρ : rbg (Elem.uEps ε,Vsharp) ∈ Ioo (0 : ℝ) (forwardRadius rbg V₀ ε))
    (hMGApp : ∀ e ∈ Ioo (0 : ℝ) εMG,
      ContDiffOn ℝ 3 (forwardDatum n rbg φbg V₀ e) (Icc 0 (forwardRadius rbg V₀ e)) ∧
      (Elem.dataMass Λ (forwardRadius rbg V₀ e) (forwardDatum n rbg φbg V₀ e)
          (forwardRadius rbg V₀ e) ≤
        1-(7/4 : ℝ)/Elem.dataGamma (forwardRadius rbg V₀ e)
          (forwardDatum n rbg φbg V₀ e) (forwardRadius rbg V₀ e) ∧
        1-(7/4 : ℝ)/Elem.dataGamma (forwardRadius rbg V₀ e)
          (forwardDatum n rbg φbg V₀ e) (forwardRadius rbg V₀ e) < 1) ∧
      ∀ (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 2 Λ (forwardRadius rbg V₀ e)
          (forwardDatum n rbg φbg V₀ e) D Ω r φ →
          D = domainOfDependence (forwardRadius rbg V₀ e)) :
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      IsMaximalDevelopment 2 Λ (forwardRadius rbg V₀ ε)
        (forwardDatum n rbg φbg V₀ ε) (domainOfDependence (forwardRadius rbg V₀ ε)) Ω r φ ∧
      IsDevelopment 2 Λ (rbg (Elem.uEps ε,Vsharp)) (forwardDatum n rbg φbg V₀ ε)
        (domainOfDependence (rbg (Elem.uEps ε,Vsharp))) Ω r φ := by
  have hR : 0 < forwardRadius rbg V₀ ε := hρ.1.trans hρ.2
  have hsrc := hMGApp ε hε
  obtain ⟨Ω,r,φ,hmax⟩ := (Mga268.mgApp_nonVacuity_maximal_of_posRadius hΛ hR hsrc.1).1
  have hD := hsrc.2.2 _ Ω r φ hmax
  rw [hD] at hmax
  refine ⟨Ω,r,φ,hmax,?_⟩
  have hsub : CentreExt.centreTriangle 0 (2*rbg (Elem.uEps ε,Vsharp)) ⊆
      domainOfDependence (forwardRadius rbg V₀ ε) := by
    intro p hp
    exact ⟨hp.1,hp.2.1,hp.2.2.trans (by linarith [hρ.2])⟩
  have hrest := Rho254.isDevelopment_restrict_triangle hmax.1
    (v := 2*rbg (Elem.uEps ε,Vsharp)) (by linarith [hρ.1]) (by linarith [hρ.2]) hsub
    (φd := forwardDatum n rbg φbg V₀ ε) (fun _ _ => rfl)
  simpa only [Rho254.centreTriangle_eq_domainOfDependence,show 2*rbg (Elem.uEps ε,Vsharp)/2=rbg (Elem.uEps ε,Vsharp) by ring] using hrest

/-- Graph node BN-04/route-mgthm, finite-cone application
. The full finite-cone predecessor is
quantified over all its source inputs, rather than assuming only the
single inclusion to be proved. -/
theorem bn04_route_mgthm_application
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
    (hm : hawkingMass Λ D Ω r (0,2*ρ) < 1) :
    {p ∈ domainOfDependence R | p.2 ≤ 2*ρ} ⊆ D ∧ domainOfDependence ρ ⊆ D := by
  have hi := hMassGap Λ hΛ R (hρ.1.trans_le hρ.2) d hd D Ω r φ hmax
    (2*ρ) ⟨by linarith [hρ.1],by linarith [hρ.2]⟩ hm
  refine ⟨hi,?_⟩
  intro p hp
  exact hi ⟨⟨hp.1,hp.2.1,hp.2.2.trans (by linarith [hρ.2])⟩,hp.2.2⟩

end CriticalCollapse.BnChainB
