module

public import CriticalCollapse.Proofs.Cxt273.Continuation
public import CriticalCollapse.Proofs.Upg277.CPUniformRoot
public import CriticalCollapse.Proofs.Refl283.Main
public import CriticalCollapse.Proofs.CextO.ForwardGauge

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set CextO Upg277 YClass MeasureTheory CentreExt
open scoped ENNReal

/-- Graph node C3-FWD/route-anchor (amended manuscript L.2364): apply landed classicalContinuation to
the actual datum. Both unproved predecessors are taken in full, including
all C3-D1 smooth/Sobolev clauses and maximal-C2 existence. The solution
F is the source's chosen maximal C2 development. -/
theorem c3Fwd_routeAnchor_of_inputs {n : ℕ} {Λ ε V0 : ℝ}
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
  dsimp only
  intro hC3D1 hMaximalC2IsT
  have hD := hMaximalC2IsT.2 D Ω r φ hF
  rw [hD] at hF
  obtain ⟨K,hK,_,_,_,_,_,_⟩ := hC3D1.2
  obtain ⟨hd,hHol⟩ := CextO.areaHolder_of_modelGauge hF.1.1 hC3D1.1 hK
  have h3 := Cxt273.classicalContinuation Λ hΛ _ _ hd _
    (CextO.forwardHolderExponent_gt_half n) _ hHol Ω r φ hF.1
  exact c3Fwd_component_regularities h3

/-- Graph node C3-FWD/route-source:
apply the landed C3-UPG on the full closed triangle. The outgoing derivative
is positive by the landed full-triangle development lemma. C3-UPG covers
the reflected rays as well as the centre and top vertex. Both missing
family predecessors are retained in full. -/
theorem c3Fwd_routeSource_of_inputs {n : ℕ} {Λ ε V0 : ℝ}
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
  dsimp only
  intro hC3D1 hMaximalC2IsT
  have hD := hMaximalC2IsT.2 D Ω r φ hF
  rw [hD] at hF
  obtain ⟨K,hK,_,_,_,_,_,_⟩ := hC3D1.2
  obtain ⟨hd,hHol⟩ := CextO.areaHolder_of_modelGauge hF.1.1 hC3D1.1 hK
  obtain ⟨hα0,hα1,hY,_⟩ := CextO2.classicalContinuation_dataClass
    hF.1.1 (CextO.forwardHolderExponent_gt_half n) hd hHol
  obtain ⟨A,B,b0,b1,_,hUpg⟩ := Upg277.c3Upg Λ
    (min (forwardHolderExponent n) (3/4)) hΛ ⟨hα0,hα1⟩
  have hT : centreTriangle 0 (2*forwardRadius rbg V0 ε) =
      domainOfDependence (forwardRadius rbg V0 ε) := rfl
  have hv := CextO2.classicalContinuation_outgoingPositive hΛ.le hF.1
  have hreg := hUpg _ (2*forwardRadius rbg V0 ε) _ _ Ω r φ
    (by linarith only [hF.1.1]) le_rfl hF.1 hY (by rw [hT]) (by rwa [hT])
  rw [hT] at hreg
  exact ⟨hreg.1,hreg.2.1,hreg.2.2.1⟩

/-- Graph node C3-FWD: the chosen
maximal C2 solution has precisely classical orders (3,4,3) on the entire
closed forward triangle. This is route-anchor with the full named
predecessor conclusions, with no uniform bound in epsilon. -/
theorem c3Fwd_of_inputs {n : ℕ} {Λ ε V0 : ℝ}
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
  exact c3Fwd_routeAnchor_of_inputs hΛ hF

end CriticalCollapse.C3Fwd
