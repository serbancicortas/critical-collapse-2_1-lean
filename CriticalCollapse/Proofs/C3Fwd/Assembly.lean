module

public import CriticalCollapse.Proofs.C3Fwd.Data
public import CriticalCollapse.Proofs.C3Fwd.Maximal
public import CriticalCollapse.Proofs.C3Fwd.Routes

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set CextO Upg277 YClass MeasureTheory
open scoped ENNReal

/-- Graph node C3-FWD (466–467,527):
compose the proved C3-D1 transfer and maximal-C2 assembly before applying
the anchor route. Only the full H4-AREA and MG-APP predecessor conclusions
remain. The positive source radius is proved from the source's chosen
maximal C2 development F, so it is not an additional premise here.
The family threshold precedes epsilon; the Holder constants follow it. -/
theorem c3Fwd_of_predecessors {n : ℕ} {Λ V0 εfam εMG : ℝ}
    {rbg φbg : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hεfam : εfam ≤ εMG)
    (hMGApp : 0 < εMG ∧ ∀ ε ∈ Ioo 0 εMG,
      let R := forwardRadius rbg V0 ε
      let d := forwardDatum n rbg φbg V0 ε
      ContDiffOn ℝ 3 d (Icc 0 R) ∧
      Elem.dataMass Λ R d R ≤ 1-(7/4:ℝ)/Elem.dataGamma R d R ∧
      1-(7/4:ℝ)/Elem.dataGamma R d R < 1 ∧
      ∀ (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 2 Λ R d D Ω r φ → D = domainOfDependence R)
    (ε : ℝ) (hε : ε ∈ Ioo 0 εfam)
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hF : IsMaximalDevelopment 2 Λ (forwardRadius rbg V0 ε)
      (forwardDatum n rbg φbg V0 ε) D Ω r φ) :
    let R := forwardRadius rbg V0 ε
    let d := forwardDatum n rbg φbg V0 ε
    let J := Icc 0 R
    (hH4Area :
    ContDiffOn ℝ 3 d J ∧
    (∃ K : ℝ, ∀ x ∈ J, ∀ y ∈ J,
      |iteratedDerivWithin 3 d J x-iteratedDerivWithin 3 d J y| ≤ K*|x-y|^forwardHolderExponent n) ∧
    AbsolutelyContinuousOnInterval (iteratedDerivWithin 3 d J) 0 (R) ∧
    (∀ j : ℕ, j ≤ 4 → MemLp (iteratedDerivWithin j d J) 2 (volume.restrict J)) ∧
    (∀ j : ℕ, j < 4 → ∀ ψ : ℝ → ℝ, ContDiffOn ℝ 1 ψ J → ψ 0=0 → ψ (R)=0 →
      (∫ x in 0..R, iteratedDerivWithin j d J x*derivWithin ψ J x) =
        -(∫ x in 0..R, iteratedDerivWithin (j+1) d J x*ψ x)) ∧
    (∀ j : ℕ, j ≤ 4 → IntegrableOn (fun r => (1+r^2)^j*(iteratedDerivWithin j d J r)^2*r) J) ∧
    (n=4 → ∀ p : ℝ, 0 < p → p < 23/9 → MemLp (iteratedDerivWithin 4 d J)
      (ENNReal.ofReal p) (volume.restrict J)) ∧
    (n=4 → ∃ C : ℝ, 0 ≤ C ∧ ∀ V ∈ forwardConeInterval n V0 ε,
      |iteratedDerivWithin 4 (fun W => φbg (Elem.uEps ε,W)) (forwardConeInterval n V0 ε) V| ≤
        C*(1+|V|^(-(9/23:ℝ)))) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) d (Ico 0 (rbg (Elem.uEps ε,0)))) →
    ContDiffOn ℝ 3 Ω (domainOfDependence R) ∧
    ContDiffOn ℝ 4 r (domainOfDependence R) ∧
    ContDiffOn ℝ 3 φ (domainOfDependence R) := by
  dsimp only
  intro hH4Area
  have hD1 := c3D1_of_inputs hF.1.1 hH4Area
  have hMax := c3Fwd_maximalC2IsT_of_inputs hΛ hεfam hMGApp ε hε hF.1.1
  exact c3Fwd_routeAnchor_of_inputs hΛ hF hD1 hMax

end CriticalCollapse.C3Fwd
