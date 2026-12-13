module

public import CriticalCollapse.Proofs.Upg277.Forward
public import CriticalCollapse.Proofs.Mga268.Maximal
public import CriticalCollapse.Proofs.LocPos.DataMass

@[expose] public section
namespace CriticalCollapse.Upg277
open Set CextO

/-- Graph node C3-FWD#maximal-c2-is-T, exact mass-gap application
(1363–1368):
the actual data-mass bound and the finite-cone predecessor implication
give equality of every maximal domain with T. The data-mass bridge is
proved internally, including the cone endpoint. The unproved mass-gap
predecessor is retained verbatim under this conditional name. -/
theorem c3Fwd_maximalC2_domain_of_massGap_inputs
    (hGap : ∀ (Λ R : ℝ) (d : ℝ → ℝ) (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      Λ < 0 → 0 < R → ContDiffOn ℝ 3 d (Icc 0 R) →
      IsMaximalDevelopment 2 Λ R d D Ω r φ →
      ∀ v0 : ℝ, v0 ∈ Ioc 0 (2*R) → hawkingMass Λ D Ω r (0,v0) < 1 →
      {p ∈ domainOfDependence R | p.2 ≤ v0} ⊆ D)
    {Λ V0 ε : ℝ} {n : ℕ} {rbg φbg : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0)
    (hd : ContDiffOn ℝ 3 (forwardDatum n rbg φbg V0 ε) (Icc 0 (forwardRadius rbg V0 ε)))
    (hMass : Elem.dataMass Λ (forwardRadius rbg V0 ε) (forwardDatum n rbg φbg V0 ε)
      (forwardRadius rbg V0 ε) < 1) :
    ∀ (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      IsMaximalDevelopment 2 Λ (forwardRadius rbg V0 ε) (forwardDatum n rbg φbg V0 ε) D Ω r φ →
      D=domainOfDependence (forwardRadius rbg V0 ε) := by
  intro D Ω r φ hm
  let R := forwardRadius rbg V0 ε
  have hR : 0 < R := hm.1.1
  have htrace := (LocPos.mgDataMass hΛ hd hm.1 (v := 2*R) ⟨by positivity,le_rfl⟩).2.2
  rw [show 2*R/2=R by ring] at htrace
  have hmass : hawkingMass Λ D Ω r (0,2*R) < 1 := by rw [htrace]; exact hMass
  have hinc := hGap Λ R (forwardDatum n rbg φbg V0 ε) D Ω r φ hΛ hR hd hm (2*R)
    ⟨by positivity,le_rfl⟩ hmass
  apply le_antisymm hm.1.2.1
  intro p hp
  exact hinc ⟨hp,hp.2.2⟩

/-- Graph node C3-FWD#maximal-c2-is-T:
GT-MAX2 supplies non-vacuity and uniqueness from the concrete C3 datum;
the finite-cone mass-gap implication and actual data-mass bound supply
the whole closed triangle. No maximal-domain equality is assumed. -/
theorem c3Fwd_maximalC2_of_massGap_inputs
    (hGap : ∀ (Λ R : ℝ) (d : ℝ → ℝ) (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      Λ < 0 → 0 < R → ContDiffOn ℝ 3 d (Icc 0 R) →
      IsMaximalDevelopment 2 Λ R d D Ω r φ →
      ∀ v0 : ℝ, v0 ∈ Ioc 0 (2*R) → hawkingMass Λ D Ω r (0,v0) < 1 →
      {p ∈ domainOfDependence R | p.2 ≤ v0} ⊆ D)
    {Λ V0 ε : ℝ} {n : ℕ} {rbg φbg : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hR : 0 < forwardRadius rbg V0 ε)
    (hd : ContDiffOn ℝ 3 (forwardDatum n rbg φbg V0 ε) (Icc 0 (forwardRadius rbg V0 ε)))
    (hMass : Elem.dataMass Λ (forwardRadius rbg V0 ε) (forwardDatum n rbg φbg V0 ε)
      (forwardRadius rbg V0 ε) < 1) :
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      IsMaximalDevelopment 2 Λ (forwardRadius rbg V0 ε) (forwardDatum n rbg φbg V0 ε)
        (domainOfDependence (forwardRadius rbg V0 ε)) Ω r φ ∧
      ∀ (D' : Set (ℝ × ℝ)) (Ω' r' φ' : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 2 Λ (forwardRadius rbg V0 ε) (forwardDatum n rbg φbg V0 ε) D' Ω' r' φ' →
        D'=domainOfDependence (forwardRadius rbg V0 ε) ∧
        EqOn Ω' Ω (domainOfDependence (forwardRadius rbg V0 ε)) ∧
        EqOn r' r (domainOfDependence (forwardRadius rbg V0 ε)) ∧
        EqOn φ' φ (domainOfDependence (forwardRadius rbg V0 ε)) := by
  obtain ⟨D,Ω,r,φ,hm,hunique⟩ := Mga268.gtMax2_exists_unique hΛ hR (Or.inl hd)
  have hD := c3Fwd_maximalC2_domain_of_massGap_inputs hGap hΛ hd hMass D Ω r φ hm
  subst D
  exact ⟨Ω,r,φ,hm,hunique⟩

end CriticalCollapse.Upg277
