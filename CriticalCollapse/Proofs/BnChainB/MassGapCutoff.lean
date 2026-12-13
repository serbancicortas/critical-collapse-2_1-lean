module

public import CriticalCollapse.Proofs.BnChainB.ForwardCutoff
public import CriticalCollapse.Proofs.Upg277.ForwardMassGapBridge

@[expose] public section
namespace CriticalCollapse.BnChainB
open Set Function CextO

/-- Graph node BN-04/route-mgthm, endpoint application helper
: one endpoint data-mass bound gives
non-vacuous maximal existence on the full cone and every smaller-cone
restriction of the same fields. The complete finite-cone implication is
retained. The datum regularity and endpoint mass here are analytic inputs,
still to be obtained from the complete BN-02/BN-03 source conclusions;
neither input is represented as an export of either predecessor. -/
theorem bn04_route_mgthm_all_restrictions
    (hMassGap : ∀ (Λ : ℝ), Λ < 0 → ∀ (R : ℝ), 0 < R → ∀ d : ℝ → ℝ,
      ContDiffOn ℝ 3 d (Icc 0 R) →
      ∀ (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 2 Λ R d D Ω r φ → ∀ v₀ ∈ Ioc (0 : ℝ) (2*R),
          hawkingMass Λ D Ω r (0,v₀) < 1 →
          {p ∈ domainOfDependence R | p.2 ≤ v₀} ⊆ D)
    {n : ℕ} {Λ V₀ ε : ℝ} {rbg φbg : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hR : 0 < forwardRadius rbg V₀ ε)
    (hd : ContDiffOn ℝ 3 (forwardDatum n rbg φbg V₀ ε)
      (Icc 0 (forwardRadius rbg V₀ ε)))
    (hm : Elem.dataMass Λ (forwardRadius rbg V₀ ε)
      (forwardDatum n rbg φbg V₀ ε) (forwardRadius rbg V₀ ε) < 1) :
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      IsMaximalDevelopment 2 Λ (forwardRadius rbg V₀ ε)
        (forwardDatum n rbg φbg V₀ ε)
        (domainOfDependence (forwardRadius rbg V₀ ε)) Ω r φ ∧
      ∀ ρ ∈ Ioc (0 : ℝ) (forwardRadius rbg V₀ ε),
        IsDevelopment 2 Λ ρ (forwardDatum n rbg φbg V₀ ε)
          (domainOfDependence ρ) Ω r φ := by
  have hGap := fun (L R : ℝ) (d : ℝ → ℝ) (D : Set (ℝ × ℝ))
      (Ω r φ : ℝ × ℝ → ℝ) (hL : L < 0) (hpos : 0 < R)
      (hc : ContDiffOn ℝ 3 d (Icc 0 R))
      (hmax : IsMaximalDevelopment 2 L R d D Ω r φ) =>
    hMassGap L hL R hpos d hc D Ω r φ hmax
  obtain ⟨Ω,r,φ,hmax,_⟩ :=
    Upg277.c3Fwd_maximalC2_of_massGap_inputs hGap hΛ hR hd hm
  refine ⟨Ω,r,φ,hmax,?_⟩
  intro ρ hρ
  have hsub : CentreExt.centreTriangle 0 (2*ρ) ⊆
      domainOfDependence (forwardRadius rbg V₀ ε) := by
    intro p hp
    exact ⟨hp.1,hp.2.1,hp.2.2.trans (by linarith [hρ.2])⟩
  have hrest := Rho254.isDevelopment_restrict_triangle hmax.1
    (v := 2*ρ) (by linarith [hρ.1]) (by linarith [hρ.2]) hsub
    (φd := forwardDatum n rbg φbg V₀ ε) (fun _ _ => rfl)
  simpa only [Rho254.centreTriangle_eq_domainOfDependence,
    show (2*ρ)/2=ρ by ring] using hrest

/-- Graph node BN-04/route-mgthm, actual inverse-cutoff application
: the source chart lower
slope and background radial slope place the cutoff strictly inside the
physical cone. The endpoint mass bound, complete finite-cone implication
and landed non-vacuity then construct the full maximal C2 development
and its regular-centre restriction at this cutoff. No development,
cutoff-mass estimate, cutoff membership or MG-APP conclusion is supplied.
The analytic datum/mass inputs still require complete BN-02/BN-03
instantiation before this helper proves the graph application. -/
theorem bn04_route_mgthm_with_cutoffs
    (hMassGap : ∀ (Λ : ℝ), Λ < 0 → ∀ (R : ℝ), 0 < R → ∀ d : ℝ → ℝ,
      ContDiffOn ℝ 3 d (Icc 0 R) →
      ∀ (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 2 Λ R d D Ω r φ → ∀ v₀ ∈ Ioc (0 : ℝ) (2*R),
          hawkingMass Λ D Ω r (0,v₀) < 1 →
          {p ∈ domainOfDependence R | p.2 ≤ v₀} ⊆ D)
    {n : ℕ} {Λ V₀ Vsharp κ ε : ℝ} {rbg φbg : ℝ × ℝ → ℝ}
    {tildeV : ℝ → ℝ}
    (hΛ : Λ < 0) (hV₀ : 0 < V₀) (hκ : 0 < κ) (hsharp : 0 < Vsharp)
    (hwidth : Vsharp ≤ κ*V₀/2)
    (hT : ContDiffOn ℝ 1 tildeV (Icc 0 V₀)) (hTzero : tildeV 0 = 0)
    (hTp : ∀ x ∈ Icc 0 V₀, κ ≤ derivWithin tildeV (Icc 0 V₀) x)
    (hR : ContDiffOn ℝ 1 (fun V => rbg (Elem.uEps ε,V)) (Icc 0 V₀))
    (hRzero : 0 ≤ rbg (Elem.uEps ε,0))
    (hRp : ∀ x ∈ Icc 0 V₀,
      0 < derivWithin (fun V => rbg (Elem.uEps ε,V)) (Icc 0 V₀) x)
    (hd : ContDiffOn ℝ 3 (forwardDatum n rbg φbg V₀ ε)
      (Icc 0 (forwardRadius rbg V₀ ε)))
    (hm : Elem.dataMass Λ (forwardRadius rbg V₀ ε)
      (forwardDatum n rbg φbg V₀ ε) (forwardRadius rbg V₀ ε) < 1) :
    let Vsharpε := invFunOn tildeV (Icc 0 V₀) Vsharp
    let ρ₀ := rbg (Elem.uEps ε,Vsharpε)
    Vsharpε ∈ Ioo (0 : ℝ) V₀ ∧ tildeV Vsharpε = Vsharp ∧
    ρ₀ ∈ Ioo (0 : ℝ) (forwardRadius rbg V₀ ε) ∧
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      IsMaximalDevelopment 2 Λ (forwardRadius rbg V₀ ε)
        (forwardDatum n rbg φbg V₀ ε)
        (domainOfDependence (forwardRadius rbg V₀ ε)) Ω r φ ∧
      IsDevelopment 2 Λ ρ₀ (forwardDatum n rbg φbg V₀ ε)
        (domainOfDependence ρ₀) Ω r φ := by
  intro Vsharpε ρ₀
  have hg := bn04_cutoff_geometry hV₀ hκ hsharp hwidth hT hTzero hTp hR hRzero hRp
  have hρ : ρ₀ ∈ Ioo (0 : ℝ) (forwardRadius rbg V₀ ε) := hg.2.2
  obtain ⟨Ω,r,φ,hmax,hrest⟩ :=
    bn04_route_mgthm_all_restrictions hMassGap hΛ (hρ.1.trans hρ.2) hd hm
  exact ⟨hg.1,hg.2.1,hρ,Ω,r,φ,hmax,hrest ρ₀ ⟨hρ.1,hρ.2.le⟩⟩

end CriticalCollapse.BnChainB
