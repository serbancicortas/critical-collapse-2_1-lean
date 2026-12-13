module

public import CriticalCollapse.Proofs.BnChainB.MassGapCutoff
public import CriticalCollapse.Proofs.MgEndB.MassGap

@[expose] public section
namespace CriticalCollapse.BnChainB
open Set CextO

/-- Graph node BN-04/route-mgthm, complete finite-cone predecessor
: discharge the entire physical-mass
finite-cone implication using the proved mass-gap theorem and the landed
data-mass identification. The endpoint is included. No finite-cone
conclusion or analytic predecessor is supplied as a hypothesis. -/
theorem bn04_finiteCone (Λ : ℝ) (hΛ : Λ < 0) (R : ℝ)
    (d : ℝ → ℝ) (hd : ContDiffOn ℝ 3 d (Icc 0 R))
    (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ)
    (hmax : IsMaximalDevelopment 2 Λ R d D Ω r φ)
    (v₀ : ℝ) (hv : v₀ ∈ Ioc (0 : ℝ) (2*R))
    (hm : hawkingMass Λ D Ω r (0,v₀) < 1) :
    {p ∈ domainOfDependence R | p.2 ≤ v₀} ⊆ D := by
  have hρ : v₀/2 ∈ Ioc (0 : ℝ) R := ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have heq := (LocPos.mgDataMass hΛ hd hmax.1 (v := v₀) ⟨hv.1.le,hv.2⟩).2.2
  have hdata : Elem.dataMass Λ R d (v₀/2) < 1 := heq.symm.trans_lt hm
  have hinc := (MgEndB.mgThm hΛ hd hρ hdata hmax).1
  simpa only [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] using hinc

/-- Graph node BN-04/route-mgthm, actual datum application
: data mass below one implies both the
finite-cone inclusion and a development on the smaller cone, with the
finite-cone predecessor discharged. The analytic datum and mass inputs
still require complete BN-02/BN-03 instantiation. -/
theorem bn04_route_data_mass
    {Λ R ρ : ℝ} {d : ℝ → ℝ} {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hρ : ρ ∈ Ioc (0 : ℝ) R)
    (hd : ContDiffOn ℝ 3 d (Icc 0 R))
    (hmax : IsMaximalDevelopment 2 Λ R d D Ω r φ)
    (hm : Elem.dataMass Λ R d ρ < 1) :
    {p ∈ domainOfDependence R | p.2 ≤ 2*ρ} ⊆ D ∧
      IsDevelopment 2 Λ ρ d (domainOfDependence ρ) Ω r φ := by
  exact bn04_route_mgthm_of_data_mass (fun Λ hΛ R _hR => bn04_finiteCone Λ hΛ R) hΛ hρ hd hmax hm

/-- Graph node BN-04, full-cone existence and every restriction
: the actual forward datum's endpoint
mass bound constructs a full maximal C2 solution and all positive
smaller-cone restrictions of the same fields. The finite-cone theorem
is proved internally; datum and endpoint mass remain analytic inputs. -/
theorem bn04_all_restrictions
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
  exact bn04_route_mgthm_all_restrictions (fun Λ hΛ R _hR => bn04_finiteCone Λ hΛ R) hΛ hR hd hm

/-- Graph node BN-04, actual inverse-cutoff application
(317–326): derive the inverse cutoff,
strict radius geometry, full maximal existence and its restriction.
The complete finite-cone theorem is no longer an open hypothesis.
Full background/chart suppliers and the BN-03 endpoint mass application
remain separate source obligations. -/
theorem bn04_with_cutoffs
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
    let Vsharpε := Function.invFunOn tildeV (Icc 0 V₀) Vsharp
    let ρ₀ := rbg (Elem.uEps ε,Vsharpε)
    Vsharpε ∈ Ioo (0 : ℝ) V₀ ∧ tildeV Vsharpε = Vsharp ∧
    ρ₀ ∈ Ioo (0 : ℝ) (forwardRadius rbg V₀ ε) ∧
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      IsMaximalDevelopment 2 Λ (forwardRadius rbg V₀ ε)
        (forwardDatum n rbg φbg V₀ ε)
        (domainOfDependence (forwardRadius rbg V₀ ε)) Ω r φ ∧
      IsDevelopment 2 Λ ρ₀ (forwardDatum n rbg φbg V₀ ε)
        (domainOfDependence ρ₀) Ω r φ := by
  exact bn04_route_mgthm_with_cutoffs (fun Λ hΛ R _hR => bn04_finiteCone Λ hΛ R) hΛ hV₀ hκ hsharp hwidth
    hT hTzero hTp hR hRzero hRp hd hm

end CriticalCollapse.BnChainB
