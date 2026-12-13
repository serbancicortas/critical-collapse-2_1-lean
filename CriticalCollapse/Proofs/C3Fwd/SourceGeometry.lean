module

public import CriticalCollapse.Proofs.C3Fwd.Data
public import CriticalCollapse.Proofs.C3Fwd.Maximal
public import CriticalCollapse.Proofs.P51x289.Geometry

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set CextO Upg277 YClass MeasureTheory
open scoped ENNReal

/-- Graph node C3-D1 (502): source-bound
conditional export with the full H4-AREA and full B0-RPOS conclusions.
B0-RPOS is inherited through H4-AREA and B0-BG. The source background
has domains P and Gamma, positive width V0 and u_epsilon in (u_in,0).
The positive endpoint radius is proved, not assumed. Both background
positivity clauses are retained, including the unused interior clause. -/
theorem c3D1_of_source_predecessors {n : ℕ} {V0 uIn : ℝ}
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
  dsimp only
  intro hH4Area
  have hp : (Elem.uEps ε,V0) ∈ P51x289.exterior uIn V0 :=
    ⟨⟨hueps.1.le,hueps.2⟩,⟨hV0.le,le_rfl⟩⟩
  have hpos := hB0Rpos.2 _ hp
  have hR : 0 < forwardRadius rbg V0 ε :=
    hpos.2.2.trans_le (hpos.2.1.trans hpos.1)
  exact c3D1_of_inputs hR hH4Area

/-- Graph node C3-FWD#maximal-c2-is-T: the full source B0-RPOS conclusion proves the
actual cone radius positive, landed GT-MAX2 supplies existence, and the
full MG-APP conclusion identifies every maximal domain. No positive-radius
proof step is an extra hypothesis of this source-bound export. -/
theorem c3Fwd_maximalC2IsT_of_source_predecessors
    {n : ℕ} {Λ V0 uIn εfam εMG : ℝ}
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
  have hp : (Elem.uEps ε,V0) ∈ P51x289.exterior uIn V0 :=
    ⟨⟨hueps.1.le,hueps.2⟩,⟨hV0.le,le_rfl⟩⟩
  have hpos := hB0Rpos.2 _ hp
  have hR : 0 < forwardRadius rbg V0 ε :=
    hpos.2.2.trans_le (hpos.2.1.trans hpos.1)
  exact c3Fwd_maximalC2IsT_of_inputs hΛ hεfam hMGApp ε hε hR

end CriticalCollapse.C3Fwd
