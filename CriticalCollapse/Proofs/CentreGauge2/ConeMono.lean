module

public import CriticalCollapse.Proofs.LocPos.DataMass
public import CriticalCollapse.Proofs.BpMon4.BPMON

@[expose] public section

namespace CriticalCollapse.CentreGauge2

open Set

/-- Graph node MG-CONE-MONO: the cone mass agrees
with the data mass. This is the mass clause of MG-DATA-MASS using only the
regularity already supplied by the development. -/
theorem mgConeMono_mass_eq {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ)
    {v : ℝ} (hv : v ∈ Icc 0 (2 * R)) :
    hawkingMass Λ D Ω2 r (0, v) = Elem.dataMass Λ R φd (v / 2) := by
  have hΩ := Gt06b.gt06_coneOmegaFormula h hv
  change Ω2 (0, v) = Elem.dataOmega2 R φd (v / 2) at hΩ
  have hu := LocPos.mgDataMass_conePartialU hΛ h hv
  have hr := (Gt06b.gt06_coneRadiusAndScalar h (p := (0, v)) ⟨rfl, hv.1, hv.2⟩).1
  have hv' := Gt06b.gt06_coneRadiusDerivative h hv
  unfold hawkingMass Elem.dataMass
  rw [hΩ, hu, hv', hr, abs_of_neg hΛ]
  ring

/-- Graph node MG-CONE-MONO: the incoming radius
partial is at most minus one half everywhere on the closed initial cone. -/
theorem mgConeMono_partialU {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ)
    {v : ℝ} (hv : v ∈ Icc 0 (2 * R)) : partialU D r (0, v) ≤ -1 / 2 := by
  rw [LocPos.mgDataMass_conePartialU hΛ h hv]
  have hI : 0 ≤ ∫ s in (0 : ℝ)..(v / 2), Elem.dataOmega2 R φd s * s := by
    apply intervalIntegral.integral_nonneg (by linarith [hv.1])
    intro s hs
    exact mul_nonneg (Elem.dataOmega2_pos R φd s).le hs.1
  have hprod := mul_nonneg (abs_nonneg Λ) hI
  linarith

/-- Graph node MG-CONE-MONO: both pointwise cone
bounds and nondecreasing data mass, including the two cone endpoints, for
any development under the standing negative cosmological constant. -/
theorem mgConeMono_of_neg {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ) :
    (∀ v ∈ Icc 0 (2 * R), partialU D r (0, v) ≤ -1 / 2 ∧
      partialV D (fun q => hawkingMass Λ D Ω2 r q) (0, v) =
        -4 * (Ω2 (0, v))⁻¹ * partialU D r (0, v) * r (0, v) *
          partialV D φ (0, v) ^ 2 ∧
      0 ≤ partialV D (fun q => hawkingMass Λ D Ω2 r q) (0, v)) ∧
    MonotoneOn (Elem.dataMass Λ R φd) (Icc 0 R) := by
  constructor
  · intro v hv
    have hp : (0, v) ∈ D := h.2.2.2.2.1 ⟨rfl, hv.1, hv.2⟩
    refine ⟨mgConeMono_partialU hΛ h hv, ?_, ?_⟩
    · exact Ident.gt01_hawkingMass_dv h.2.2.2.2.2.1 hp
        (DoubleNull.mem_closure_interior_of_isDevelopment h hp)
    · exact (BpMon4.gt08_massDerivativeSigns h hΛ hp).1
  · intro ρ₁ hρ₁ ρ₂ hρ₂ h12
    have hv₁ : 2 * ρ₁ ∈ Icc 0 (2 * R) := by
      constructor <;> linarith [hρ₁.1, hρ₁.2]
    have hv₂ : 2 * ρ₂ ∈ Icc 0 (2 * R) := by
      constructor <;> linarith [hρ₂.1, hρ₂.2]
    have hmass := BpMon4.bpMon_massMonotoneOnSegment h hΛ
      (u := 0) (v₁ := 2 * ρ₁) (v₂ := 2 * ρ₂) (by linarith) (by
        intro s hs
        rw [uIcc_of_le (by linarith : 2 * ρ₁ ≤ 2 * ρ₂)] at hs
        exact h.2.2.2.2.1 ⟨rfl, by linarith [hρ₁.1, hs.1],
          by linarith [hρ₂.2, hs.2]⟩)
    rw [mgConeMono_mass_eq hΛ h hv₁, mgConeMono_mass_eq hΛ h hv₂] at hmass
    simpa using hmass

end CriticalCollapse.CentreGauge2
