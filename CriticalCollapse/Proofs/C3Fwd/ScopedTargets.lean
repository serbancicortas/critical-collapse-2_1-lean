module

public import CriticalCollapse.Proofs.C3Fwd.SourceGeometry
public import CriticalCollapse.Proofs.C3Fwd.Assembly

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set CextO Upg277 YClass MeasureTheory CentreExt
open scoped ENNReal

/-- Graph node C3-D1 (C3-FUTURE-CENTRE L450–452,502): source-scoped conditional export
with n at least four. Every original predecessor conclusion and its
quantifier order is retained verbatim. The earlier unrestricted analytic
lemma remains available. -/
theorem c3D1_scoped_of_source_predecessors {n : ℕ} (hn : 4 ≤ n) {V0 uIn : ℝ}
    {rbg φbg : ℝ × ℝ → ℝ} {P Γ : Set (ℝ × ℝ)} (hV0 : 0 < V0)
    (hB0Rpos :
      (∀ p ∈ P \ Γ, 0 < rbg p) ∧
      ∀ p ∈ P51x289.exterior uIn V0,
        rbg (p.1,0) ≤ rbg p ∧ |p.1|/2 ≤ rbg (p.1,0) ∧ 0 < |p.1|/2)
    (ε : ℝ) (hueps : Elem.uEps ε ∈ Ioo uIn 0) :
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
    let f := fun v => d (v/2)
    let I := Icc 0 (2*R)
    let α := min (forwardHolderExponent n) (3/4)
    ContDiffOn ℝ 3 f I ∧ ∃ K : ℝ,
      (∀ x ∈ I, ∀ y ∈ I,
        |iteratedDerivWithin 3 f I x-iteratedDerivWithin 3 f I y| ≤ K*|x-y|^forwardHolderExponent n) ∧
      (∀ ρ1 ∈ Ioo 0 (rbg (Elem.uEps ε,0)),
        ContDiffOn ℝ (⊤ : ℕ∞) f (Icc 0 (2*ρ1))) ∧
      1/2 < α ∧ α < 1 ∧ MemY3 α (2*R) f ∧
      y3Semi α (2*R) f ≤ max K 0*(2*R)^(forwardHolderExponent n-α+1/2) ∧
      y3Semi α (2*R) f ≤ (2*R)^(1/2:ℝ)*holderSemi α (2*R) (iteratedDerivWithin 3 f I) ∧
      (n=4 → AbsolutelyContinuousOnInterval (iteratedDerivWithin 3 f I) 0 (2*R) ∧
        (∀ j : ℕ, j ≤ 4 → ∀ p : ℝ, 0 < p → p < 23/9 →
          MemLp (iteratedDerivWithin j f I) (ENNReal.ofReal p) (volume.restrict I)) ∧
        (∀ j : ℕ, j < 4 → ∀ ψ : ℝ → ℝ, ContDiffOn ℝ 1 ψ I → ψ 0=0 → ψ (2*R)=0 →
          (∫ x in 0..2*R, iteratedDerivWithin j f I x*derivWithin ψ I x) =
            -(∫ x in 0..2*R, iteratedDerivWithin (j+1) f I x*ψ x))) := by
  exact c3D1_of_source_predecessors (n := n) hV0 hB0Rpos ε hueps

/-- Graph node C3-FWD#maximal-c2-is-T (C3-FUTURE-CENTRE L466): source-scoped conditional export
with n at least four. Every original predecessor conclusion and its
quantifier order is retained verbatim. The earlier unrestricted analytic
lemma remains available. -/
theorem c3Fwd_maximalC2IsT_scoped_of_source_predecessors
    {n : ℕ} (hn : 4 ≤ n) {Λ V0 uIn εfam εMG : ℝ}
    {rbg φbg : ℝ × ℝ → ℝ} {P Γ : Set (ℝ × ℝ)}
    (hΛ : Λ < 0) (hV0 : 0 < V0) (hεfam : εfam ≤ εMG)
    (hB0Rpos :
      (∀ p ∈ P \ Γ, 0 < rbg p) ∧
      ∀ p ∈ P51x289.exterior uIn V0,
        rbg (p.1,0) ≤ rbg p ∧ |p.1|/2 ≤ rbg (p.1,0) ∧ 0 < |p.1|/2)
    (hMGApp : 0 < εMG ∧ ∀ ε ∈ Ioo 0 εMG,
      let R := forwardRadius rbg V0 ε
      let d := forwardDatum n rbg φbg V0 ε
      ContDiffOn ℝ 3 d (Icc 0 R) ∧
      Elem.dataMass Λ R d R ≤ 1-(7/4:ℝ)/Elem.dataGamma R d R ∧
      1-(7/4:ℝ)/Elem.dataGamma R d R < 1 ∧
      ∀ (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 2 Λ R d D Ω r φ → D = domainOfDependence R)
    (ε : ℝ) (hε : ε ∈ Ioo 0 εfam)
    (hueps : Elem.uEps ε ∈ Ioo uIn 0) :
    let R := forwardRadius rbg V0 ε
    let d := forwardDatum n rbg φbg V0 ε
    (∃ Ω r φ : ℝ × ℝ → ℝ,
      IsMaximalDevelopment 2 Λ R d (domainOfDependence R) Ω r φ) ∧
    ∀ (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      IsMaximalDevelopment 2 Λ R d D Ω r φ → D = domainOfDependence R := by
  exact c3Fwd_maximalC2IsT_of_source_predecessors (n := n) hΛ hV0 hεfam hB0Rpos hMGApp ε hε hueps

/-- Graph node C3-FWD/route-anchor (amended manuscript L2364): source-scoped conditional export
with n at least four. Every original predecessor conclusion and its
quantifier order is retained verbatim. The earlier unrestricted analytic
lemma remains available. -/
theorem c3Fwd_routeAnchor_scoped_of_inputs {n : ℕ} (hn : 4 ≤ n) {Λ ε V0 : ℝ}
    {rbg φbg Ω r φ : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (hΛ : Λ < 0)
    (hF : IsMaximalDevelopment 2 Λ (forwardRadius rbg V0 ε)
      (forwardDatum n rbg φbg V0 ε) D Ω r φ) :
    let R := forwardRadius rbg V0 ε
    let d := forwardDatum n rbg φbg V0 ε
    (hC3D1 :
    let f := fun v => d (v/2)
    let I := Icc 0 (2*R)
    let α := min (forwardHolderExponent n) (3/4)
    ContDiffOn ℝ 3 f I ∧ ∃ K : ℝ,
      (∀ x ∈ I, ∀ y ∈ I,
        |iteratedDerivWithin 3 f I x-iteratedDerivWithin 3 f I y| ≤ K*|x-y|^forwardHolderExponent n) ∧
      (∀ ρ1 ∈ Ioo 0 (rbg (Elem.uEps ε,0)),
        ContDiffOn ℝ (⊤ : ℕ∞) f (Icc 0 (2*ρ1))) ∧
      1/2 < α ∧ α < 1 ∧ MemY3 α (2*R) f ∧
      y3Semi α (2*R) f ≤ max K 0*(2*R)^(forwardHolderExponent n-α+1/2) ∧
      y3Semi α (2*R) f ≤ (2*R)^(1/2:ℝ)*holderSemi α (2*R) (iteratedDerivWithin 3 f I) ∧
      (n=4 → AbsolutelyContinuousOnInterval (iteratedDerivWithin 3 f I) 0 (2*R) ∧
        (∀ j : ℕ, j ≤ 4 → ∀ p : ℝ, 0 < p → p < 23/9 →
          MemLp (iteratedDerivWithin j f I) (ENNReal.ofReal p) (volume.restrict I)) ∧
        (∀ j : ℕ, j < 4 → ∀ ψ : ℝ → ℝ, ContDiffOn ℝ 1 ψ I → ψ 0=0 → ψ (2*R)=0 →
          (∫ x in 0..2*R, iteratedDerivWithin j f I x*derivWithin ψ I x) =
            -(∫ x in 0..2*R, iteratedDerivWithin (j+1) f I x*ψ x)))) →
    (hMaximalC2IsT :
      (∃ Ω0 r0 φ0 : ℝ × ℝ → ℝ,
        IsMaximalDevelopment 2 Λ R d (domainOfDependence R) Ω0 r0 φ0) ∧
      ∀ (D0 : Set (ℝ × ℝ)) (Ω0 r0 φ0 : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 2 Λ R d D0 Ω0 r0 φ0 → D0 = domainOfDependence R) →
    ContDiffOn ℝ 3 Ω (domainOfDependence R) ∧
    ContDiffOn ℝ 4 r (domainOfDependence R) ∧
    ContDiffOn ℝ 3 φ (domainOfDependence R) := by
  exact c3Fwd_routeAnchor_of_inputs (n := n) hΛ hF

/-- Graph node C3-FWD/route-source (C3-FUTURE-CENTRE L467): source-scoped conditional export
with n at least four. Every original predecessor conclusion and its
quantifier order is retained verbatim. The earlier unrestricted analytic
lemma remains available. -/
theorem c3Fwd_routeSource_scoped_of_inputs {n : ℕ} (hn : 4 ≤ n) {Λ ε V0 : ℝ}
    {rbg φbg Ω r φ : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (hΛ : Λ < 0)
    (hF : IsMaximalDevelopment 2 Λ (forwardRadius rbg V0 ε)
      (forwardDatum n rbg φbg V0 ε) D Ω r φ) :
    let R := forwardRadius rbg V0 ε
    let d := forwardDatum n rbg φbg V0 ε
    (hC3D1 :
    let f := fun v => d (v/2)
    let I := Icc 0 (2*R)
    let α := min (forwardHolderExponent n) (3/4)
    ContDiffOn ℝ 3 f I ∧ ∃ K : ℝ,
      (∀ x ∈ I, ∀ y ∈ I,
        |iteratedDerivWithin 3 f I x-iteratedDerivWithin 3 f I y| ≤ K*|x-y|^forwardHolderExponent n) ∧
      (∀ ρ1 ∈ Ioo 0 (rbg (Elem.uEps ε,0)),
        ContDiffOn ℝ (⊤ : ℕ∞) f (Icc 0 (2*ρ1))) ∧
      1/2 < α ∧ α < 1 ∧ MemY3 α (2*R) f ∧
      y3Semi α (2*R) f ≤ max K 0*(2*R)^(forwardHolderExponent n-α+1/2) ∧
      y3Semi α (2*R) f ≤ (2*R)^(1/2:ℝ)*holderSemi α (2*R) (iteratedDerivWithin 3 f I) ∧
      (n=4 → AbsolutelyContinuousOnInterval (iteratedDerivWithin 3 f I) 0 (2*R) ∧
        (∀ j : ℕ, j ≤ 4 → ∀ p : ℝ, 0 < p → p < 23/9 →
          MemLp (iteratedDerivWithin j f I) (ENNReal.ofReal p) (volume.restrict I)) ∧
        (∀ j : ℕ, j < 4 → ∀ ψ : ℝ → ℝ, ContDiffOn ℝ 1 ψ I → ψ 0=0 → ψ (2*R)=0 →
          (∫ x in 0..2*R, iteratedDerivWithin j f I x*derivWithin ψ I x) =
            -(∫ x in 0..2*R, iteratedDerivWithin (j+1) f I x*ψ x)))) →
    (hMaximalC2IsT :
      (∃ Ω0 r0 φ0 : ℝ × ℝ → ℝ,
        IsMaximalDevelopment 2 Λ R d (domainOfDependence R) Ω0 r0 φ0) ∧
      ∀ (D0 : Set (ℝ × ℝ)) (Ω0 r0 φ0 : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 2 Λ R d D0 Ω0 r0 φ0 → D0 = domainOfDependence R) →
    ContDiffOn ℝ 3 Ω (domainOfDependence R) ∧
    ContDiffOn ℝ 4 r (domainOfDependence R) ∧
    ContDiffOn ℝ 3 φ (domainOfDependence R) := by
  exact c3Fwd_routeSource_of_inputs (n := n) hΛ hF

/-- Graph node C3-FWD (C3-FUTURE-CENTRE L527): source-scoped conditional export
with n at least four. Every original predecessor conclusion and its
quantifier order is retained verbatim. The earlier unrestricted analytic
lemma remains available. -/
theorem c3Fwd_scoped_of_predecessors {n : ℕ} (hn : 4 ≤ n) {Λ V0 εfam εMG : ℝ}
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
  exact c3Fwd_of_predecessors (n := n) hΛ hεfam hMGApp ε hε hF

end CriticalCollapse.C3Fwd
