module

public import CriticalCollapse.Proofs.Model2.Displays
public import CriticalCollapse.Proofs.GarfEight.Explicit

@[expose] public section

namespace CriticalCollapse.RiBoot

open Set

/-- Paper L1042-L1043: the triangular subregion used for the Region I bootstrap. -/
def bootstrapTriangle (RI : Set (ℝ × ℝ)) (lo hi : ℝ) : Set (ℝ × ℝ) :=
  RI ∩ {p | lo ≤ p.1 ∧ p.1 ≤ hi ∧ p.1 ≤ p.2 ∧ p.2 ≤ hi}

/-- Paper L1045-L1053: the three bootstrap assumptions A1 I, A2 I, A3 I.
Differences of null derivatives retain their own within-domain carriers. -/
def BootstrapAt (D : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ)
    (c δ₁ δ₂ δ₃ : ℝ) (p : ℝ × ℝ) : Prop :=
  (∫ t in p.1..p.2,
      (partialV D φ (p.1,t) - partialV GarfExact.D0 (GarfExact.phi c) (p.1,t))^2) +
    (∫ t in p.1..p.2,
      (partialU D φ (t,p.2) - partialU GarfExact.D0 (GarfExact.phi c) (t,p.2))^2) ≤
      r p * |p.1|^δ₁ ∧
  |Real.log (Ω2 p / partialV D r p) - Real.log (GarfExact.gamma c p)| ≤ |p.1|^δ₂ ∧
  |partialV D r p - partialV GarfExact.D0 GarfExact.radius p| ≤ |p.1|^δ₃

/-- Graph node P:main-proposition-region-i#bootstrap-setup-initial
(arXiv v1 L.1100-1115): all three bootstrap inequalities hold at each centre point
from the centre-normalized gauge and prescribed centre data. The exponents
are arbitrary here, in particular the source's three exponents in (0,1). -/
theorem mainPropositionRegionI_bootstrapSetupInitial
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ} {c u : ℝ}
    (hnorm : Model2.IsCenterNormalized D r)
    (hdata : Model2.HasCenterData D Ω2 φ (fun s => -c * Real.log (-s)))
    (hp : (u,u) ∈ D) (hu : u < 0) (δ₁ δ₂ δ₃ : ℝ) :
    BootstrapAt D Ω2 r φ c δ₁ δ₂ δ₃ (u,u) := by
  have hr : r (u,u) = 0 := by
    have hc : (u,u) ∈ D ∩ centerLine := ⟨hp, by simp [centerLine]⟩
    have : (u,u) ∈ {p | p ∈ D ∧ r p = 0} := hnorm.1.symm ▸ hc
    exact this.2
  have hrv := hnorm.2 u hp
  have hΩ := (hdata u hp).2.2.2.2.1
  have hG := GarfExact.garfExact_centre c u hu
  have hGrv := hG.2.2.1
  have hGΩ := hG.2.2.2.2.2.2.1
  simp only [BootstrapAt, intervalIntegral.integral_same, zero_add, hr, zero_mul,
    hrv, hΩ, GarfExact.gamma, hGΩ, hGrv]
  exact ⟨le_rfl, by simpa using Real.rpow_nonneg (abs_nonneg u) δ₂,
    by simpa using Real.rpow_nonneg (abs_nonneg u) δ₃⟩

end CriticalCollapse.RiBoot
