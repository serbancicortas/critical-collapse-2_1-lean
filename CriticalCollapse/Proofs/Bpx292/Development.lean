module

public import CriticalCollapse.Proofs.Bpx292.Strip
public import CriticalCollapse.Proofs.Bpx292.Glue
public import CriticalCollapse.Proofs.Bpx292.Existence

@[expose] public section
namespace CriticalCollapse.Bpx292
open Set Filter Topology

/-- Graph node BP-EXIST-lam: the explicit
Goursat strip and background glue construct a C³ development for every real
parameter; the landed GT-21 theorem then gives a unique maximal development.
The hypotheses are precisely the abstract B0 background data and development
used in the pending FrzBP root statement. -/
theorem bpExistLam_background {Λ R vStar : ℝ} (hv : 0 < vStar) (hvr : vStar < 2 * R)
    {φ₀ : ℝ → ℝ} (hφ₀ : ContDiffOn ℝ 3 φ₀ (Icc 0 R))
    {D₀ : Set (ℝ × ℝ)} {Ω0 r0 φ0Dev : ℝ × ℝ → ℝ}
    (hd0 : IsDevelopment 3 Λ R φ₀ D₀ Ω0 r0 φ0Dev)
    (hD₀Dom : D₀ = {p ∈ domainOfDependence R | p.1 < vStar}) :
    ∀ lam : ℝ,
      (∃ (D : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ),
        IsDevelopment 3 Λ R (phiLam φ₀ vStar lam) D Ω2 r φ) ∧
      ∃ (D : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ R (phiLam φ₀ vStar lam) D Ω2 r φ ∧
        ∀ (D' : Set (ℝ × ℝ)) (Ω2' r' φ' : ℝ × ℝ → ℝ),
          IsMaximalDevelopment 3 Λ R (phiLam φ₀ vStar lam) D' Ω2' r' φ' →
          D' = D ∧ EqOn Ω2' Ω2 D ∧ EqOn r' r D ∧ EqOn φ' φ D := by
  intro lam
  obtain ⟨v0, hv0, η, hη, ΩS, rS, φS, hs, hpos, hleft, hbottom⟩ :=
    bpExistLam_strip hv hvr hφ₀ hd0 hD₀Dom lam
  have hv0pos : 0 < v0 := lt_trans (by linarith : 0 < vStar / 2) hv0.1
  obtain ⟨Ω, r, φ, hdev⟩ := bpExistLam_glue hv hvr hv0pos hv0.2 hη.1 hη.2
    hφ₀ hd0 hD₀Dom lam hs hpos hleft hbottom
  have hex : ∃ (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      IsDevelopment 3 Λ R (phiLam φ₀ vStar lam) D Ω r φ := ⟨_, Ω, r, φ, hdev⟩
  exact ⟨hex, bpExistLam_maximal_of_development hex⟩

end CriticalCollapse.Bpx292
