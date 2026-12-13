module

public import CriticalCollapse.Proofs.C3Fwd.ForwardBackgroundComplete
public import CriticalCollapse.Proofs.C3Fwd.ExactC3

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set B0 CextO

/-- Graph node C3-FWD/route-anchor (C3-FUTURE-CENTRE L466–467,527). Apply the landed classical
continuation theorem on the full closed triangle. -/
theorem c3Fwd_routeAnchor_complete
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U Vstar : ℝ, 0 < U ∧ 0 < Vstar ∧
    ∀ uIn V0 : ℝ, |uIn| ≤ U → uIn < 0 → 0 < V0 → V0 ≤ Vstar →
    ∃ Ωbg rbg φbg : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ωbg rbg φbg ∧
      ∃ εMG > 0, ∀ εfam ≤ εMG, ∀ ε ∈ Ioo 0 εfam,
        let R := forwardRadius rbg V0 ε
        let d := forwardDatum n rbg φbg V0 ε
        ∀ (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
          IsMaximalDevelopment 2 Λ R d D Ω r φ →
          ContDiffOn ℝ 3 Ω (domainOfDependence R) ∧
          ContDiffOn ℝ 4 r (domainOfDependence R) ∧
          ContDiffOn ℝ 3 φ (domainOfDependence R) := by
  obtain ⟨U,Vstar,hU,hVstar,H⟩ := h4Area_and_maximalC2_on_landed_background n hn Λ hΛ
  refine ⟨U,Vstar,hU,hVstar,?_⟩
  intro uIn V0 hu huIn hV0 hVmax
  obtain ⟨Ωbg,rbg,φbg,hSol,εMG,hεMG,hOnCone⟩ := H uIn V0 hu huIn hV0 hVmax
  refine ⟨Ωbg,rbg,φbg,hSol,εMG,hεMG,?_⟩
  intro εfam hFam ε hε
  dsimp only
  intro D Ω r φ hF
  obtain ⟨hR,hH4,_,hHolder,_,hSmooth,hLp,hMax⟩ := hOnCone εfam hFam ε hε
  have hD1 := c3D1_transport_classes hR hHolder.1 hHolder.2 hH4.1 hLp hSmooth
  exact c3Fwd_routeAnchor_of_exact_inputs hn hΛ hF hD1
    ⟨⟨Ω,r,φ,hMax D Ω r φ hF ▸ hF⟩,hMax⟩

/-- Graph node C3-FWD/route-source (C3-FUTURE-CENTRE L466–467,527). Apply the source C3-UPG
argument on the full closed triangle, including the reflected rays. -/
theorem c3Fwd_routeSource_complete
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U Vstar : ℝ, 0 < U ∧ 0 < Vstar ∧
    ∀ uIn V0 : ℝ, |uIn| ≤ U → uIn < 0 → 0 < V0 → V0 ≤ Vstar →
    ∃ Ωbg rbg φbg : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ωbg rbg φbg ∧
      ∃ εMG > 0, ∀ εfam ≤ εMG, ∀ ε ∈ Ioo 0 εfam,
        let R := forwardRadius rbg V0 ε
        let d := forwardDatum n rbg φbg V0 ε
        ∀ (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
          IsMaximalDevelopment 2 Λ R d D Ω r φ →
          ContDiffOn ℝ 3 Ω (domainOfDependence R) ∧
          ContDiffOn ℝ 4 r (domainOfDependence R) ∧
          ContDiffOn ℝ 3 φ (domainOfDependence R) := by
  obtain ⟨U,Vstar,hU,hVstar,H⟩ := h4Area_and_maximalC2_on_landed_background n hn Λ hΛ
  refine ⟨U,Vstar,hU,hVstar,?_⟩
  intro uIn V0 hu huIn hV0 hVmax
  obtain ⟨Ωbg,rbg,φbg,hSol,εMG,hεMG,hOnCone⟩ := H uIn V0 hu huIn hV0 hVmax
  refine ⟨Ωbg,rbg,φbg,hSol,εMG,hεMG,?_⟩
  intro εfam hFam ε hε
  dsimp only
  intro D Ω r φ hF
  obtain ⟨hR,hH4,_,hHolder,_,hSmooth,hLp,hMax⟩ := hOnCone εfam hFam ε hε
  have hD1 := c3D1_transport_classes hR hHolder.1 hHolder.2 hH4.1 hLp hSmooth
  exact c3Fwd_routeSource_of_exact_inputs hn hΛ hF hD1
    ⟨⟨Ω,r,φ,hMax D Ω r φ hF ▸ hF⟩,hMax⟩

/-- Graph node C3-FWD (C3-FUTURE-CENTRE L466–467,527): the actual
maximal C2 development is classical C3 on the full closed triangle. -/
theorem c3Fwd_complete
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U Vstar : ℝ, 0 < U ∧ 0 < Vstar ∧
    ∀ uIn V0 : ℝ, |uIn| ≤ U → uIn < 0 → 0 < V0 → V0 ≤ Vstar →
    ∃ Ωbg rbg φbg : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ωbg rbg φbg ∧
      ∃ εMG > 0, ∀ εfam ≤ εMG, ∀ ε ∈ Ioo 0 εfam,
        let R := forwardRadius rbg V0 ε
        let d := forwardDatum n rbg φbg V0 ε
        ∀ (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
          IsMaximalDevelopment 2 Λ R d D Ω r φ →
          ContDiffOn ℝ 3 Ω (domainOfDependence R) ∧
          ContDiffOn ℝ 4 r (domainOfDependence R) ∧
          ContDiffOn ℝ 3 φ (domainOfDependence R) :=
  c3Fwd_routeAnchor_complete n hn Λ hΛ

end CriticalCollapse.C3Fwd
