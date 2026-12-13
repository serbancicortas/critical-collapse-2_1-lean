module

public import CriticalCollapse.Proofs.Cxt273.Continuation
public import CriticalCollapse.Proofs.CextO3.ForwardAssembly

@[expose] public section
namespace CriticalCollapse.Upg277
open Set CextO CextO2

/-- Graph node C3-FWD (527),
route-anchor: the proved classical continuation discharges the upgrade
predecessor. Only the actual C3-D1 area datum and full-triangle C2
development remain as explicit predecessor outputs. -/
theorem c3Fwd_of_area_inputs {n : ℕ} (hn : 4 ≤ n) {Λ εfam ε V0 : ℝ}
    (hΛ : Λ < 0) (hε : ε ∈ Ioo 0 εfam) {rbg φbg Ω r φ : ℝ × ℝ → ℝ}
    (hd : ContDiffOn ℝ 3 (forwardDatum n rbg φbg V0 ε)
      (Icc 0 (forwardRadius rbg V0 ε)))
    (hHol : ∃ K : ℝ, ∀ x ∈ Icc 0 (forwardRadius rbg V0 ε),
      ∀ y ∈ Icc 0 (forwardRadius rbg V0 ε),
      |iteratedDerivWithin 3 (forwardDatum n rbg φbg V0 ε)
          (Icc 0 (forwardRadius rbg V0 ε)) x -
        iteratedDerivWithin 3 (forwardDatum n rbg φbg V0 ε)
          (Icc 0 (forwardRadius rbg V0 ε)) y| ≤ K*|x-y|^forwardHolderExponent n)
    (hdev : IsDevelopment 2 Λ (forwardRadius rbg V0 ε) (forwardDatum n rbg φbg V0 ε)
      (domainOfDependence (forwardRadius rbg V0 ε)) Ω r φ) :
    IsMaximalDevelopment 3 Λ (forwardRadius rbg V0 ε) (forwardDatum n rbg φbg V0 ε)
      (domainOfDependence (forwardRadius rbg V0 ε)) Ω r φ ∧
    ContDiffOn ℝ 3 Ω (domainOfDependence (forwardRadius rbg V0 ε)) ∧
    ContDiffOn ℝ 4 r (domainOfDependence (forwardRadius rbg V0 ε)) ∧
    ContDiffOn ℝ 3 φ (domainOfDependence (forwardRadius rbg V0 ε)) := by
  apply CextO3.c3Fwd_of_area_inputs (fun Λ α R d D Ω r φ hΛ hα0 hα1 _ hd hdev a ha haR hD hv =>
    (Cxt273.c3Upg_classical_tracked hΛ ⟨hα0,hα1⟩ ha haR hdev hd hD hv).imp_right
      (fun h => ⟨h.1,h.2.1⟩)) hn hΛ hε hd hHol hdev

/-- Graph node C3-FWD#maximal-c2-is-T, conditional composition
: GT-MAX2's existence conclusion and
MG-APP's domain-identification conclusion give the actual full-triangle
maximal development. Both missing predecessor conclusions are stated
directly, and neither is claimed as a source hypothesis of the root. -/
theorem c3Fwd_maximalC2_of_inputs {Λ ε V0 : ℝ} {n : ℕ} {rbg φbg : ℝ × ℝ → ℝ}
    (hExists : ∃ (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      IsMaximalDevelopment 2 Λ (forwardRadius rbg V0 ε) (forwardDatum n rbg φbg V0 ε) D Ω r φ)
    (hMG : ∀ (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      IsMaximalDevelopment 2 Λ (forwardRadius rbg V0 ε) (forwardDatum n rbg φbg V0 ε) D Ω r φ →
      D = domainOfDependence (forwardRadius rbg V0 ε)) :
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      IsMaximalDevelopment 2 Λ (forwardRadius rbg V0 ε) (forwardDatum n rbg φbg V0 ε)
        (domainOfDependence (forwardRadius rbg V0 ε)) Ω r φ := by
  obtain ⟨D,Ω,r,φ,hm⟩ := hExists
  exact ⟨Ω,r,φ,hMG D Ω r φ hm ▸ hm⟩

/-- Graph node C3-FWD, conditional existence on all of T
(527): the three remaining source
predecessor outputs compose to a maximal classical C3 development,
including every boundary component. The upgrade is proved internally. -/
theorem c3Fwd_of_inputs {n : ℕ} (hn : 4 ≤ n) {Λ εfam ε V0 : ℝ}
    (hΛ : Λ < 0) (hε : ε ∈ Ioo 0 εfam) {rbg φbg : ℝ × ℝ → ℝ}
    (hd : ContDiffOn ℝ 3 (forwardDatum n rbg φbg V0 ε)
      (Icc 0 (forwardRadius rbg V0 ε)))
    (hHol : ∃ K : ℝ, ∀ x ∈ Icc 0 (forwardRadius rbg V0 ε),
      ∀ y ∈ Icc 0 (forwardRadius rbg V0 ε),
      |iteratedDerivWithin 3 (forwardDatum n rbg φbg V0 ε)
          (Icc 0 (forwardRadius rbg V0 ε)) x -
        iteratedDerivWithin 3 (forwardDatum n rbg φbg V0 ε)
          (Icc 0 (forwardRadius rbg V0 ε)) y| ≤ K*|x-y|^forwardHolderExponent n)
    (hExists : ∃ (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      IsMaximalDevelopment 2 Λ (forwardRadius rbg V0 ε) (forwardDatum n rbg φbg V0 ε) D Ω r φ)
    (hMG : ∀ (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      IsMaximalDevelopment 2 Λ (forwardRadius rbg V0 ε) (forwardDatum n rbg φbg V0 ε) D Ω r φ →
      D = domainOfDependence (forwardRadius rbg V0 ε)) :
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      IsMaximalDevelopment 3 Λ (forwardRadius rbg V0 ε) (forwardDatum n rbg φbg V0 ε)
        (domainOfDependence (forwardRadius rbg V0 ε)) Ω r φ ∧
      ContDiffOn ℝ 3 Ω (domainOfDependence (forwardRadius rbg V0 ε)) ∧
      ContDiffOn ℝ 4 r (domainOfDependence (forwardRadius rbg V0 ε)) ∧
      ContDiffOn ℝ 3 φ (domainOfDependence (forwardRadius rbg V0 ε)) := by
  obtain ⟨Ω,r,φ,hm⟩ := c3Fwd_maximalC2_of_inputs hExists hMG
  exact ⟨Ω,r,φ,c3Fwd_of_area_inputs hn hΛ hε hd hHol hm.1⟩

end CriticalCollapse.Upg277
