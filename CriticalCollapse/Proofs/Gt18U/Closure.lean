module

public import CriticalCollapse.Proofs.Gt18U.SourceClosure

@[expose] public section

namespace CriticalCollapse.Gt18U

open Set MeasureTheory DoubleNull Gt18p Gt18Fix.Analysis

/-- GENERAL-THEORY L.1247–1253: literal source, flux, bulk and geometry
closure conclusions, with frozen derivatives on the named ambient triangle. -/
def ClosureOn (d a C : ℝ) (Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ) : Prop :=
      (∀ s ∈ Icc 0 a,
        sourceEnergy (CentreExt.centreTriangle 0 d) r₁ r₂ φ₂ s a ≤
          C * scalarBulk (CentreExt.centreTriangle 0 d) r₁ (delta φ₁ φ₂) s a ∧
        fluxMax (CentreExt.centreTriangle 0 d) r₁ (delta φ₁ φ₂) s a ≤
          C * scalarBulk (CentreExt.centreTriangle 0 d) r₁ (delta φ₁ φ₂) s a ∧
        C * scalarBulk (CentreExt.centreTriangle 0 d) r₁ (delta φ₁ φ₂) s a ≤
          C * (∫ t in 0..s, fluxMax (CentreExt.centreTriangle 0 d) r₁ (delta φ₁ φ₂) t a) +
            C * a * fluxMax (CentreExt.centreTriangle 0 d) r₁ (delta φ₁ φ₂) s a ∧
        fluxMax (CentreExt.centreTriangle 0 d) r₁ (delta φ₁ φ₂) s a = 0 ∧
        scalarBulk (CentreExt.centreTriangle 0 d) r₁ (delta φ₁ φ₂) s a = 0 ∧
        geometryMax (CentreExt.centreTriangle 0 d) Ω₁ Ω₂ r₁ r₂ s a = 0) ∧
      (∀ p ∈ CentreExt.centreTriangle 0 a,
        partialU (CentreExt.centreTriangle 0 d) (delta φ₁ φ₂) p = 0 ∧
        partialV (CentreExt.centreTriangle 0 d) (delta φ₁ φ₂) p = 0 ∧
        delta φ₁ φ₂ p = 0 ∧ delta r₁ r₂ p = 0 ∧
        delta (fun q => Real.log (Ω₁ q)) (fun q => Real.log (Ω₂ q)) p = 0)

/-- GENERAL-THEORY L.1252–1253: explicit common source and energy coefficient. -/
noncomputable def closureConstant (K c m : ℝ) : ℝ :=
  1 + (sourceConstant K c + 1) + sourceL2Constant K c m

/-- Graph node GT-18p#source-L2-gronwall-closure (GENERAL-THEORY L.1247–1253):
closure with all constants explicit and all numerical smallness conditions derived
from the uniform cutoff by the public wrapper. -/
theorem controlled_closure {Λ d k c m : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (hk : 0 ≤ k) (hc : 0 < c) (hm : 0 < m)
    (hdw : d ≤ geometryWidth k c m) (hCδ : closureConstant k c m * d ≤ 1 / 8)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (BC : ControlledComparison Λ d k c m Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) :
    ClosureOn d d (closureConstant k c m) Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ := by
  let H := BC.comparison
  let Cs := sourceL2Constant k c m
  have hCs : 0 ≤ Cs := by
    dsimp [Cs, sourceL2Constant, preSourceConstant, forcingConstant]
    have hi := lapseEnergyConstant_nonneg (K := k) (m := m) hc
    positivity
  let Cf := sourceConstant k c + 1
  have hCf : 0 ≤ Cf := by dsimp [Cf, sourceConstant]; positivity
  have hsource := source_L2_explicit hd hk hc hm hdw BC
  have hflux := fluxMax_le_bulk_source_explicit hd hk hc BC
  have hgeozero := geometry_zero_explicit hd hd1 hk hc hm hdw BC
  have hgeom := geometry_explicit hd hd1 hk hc hm hdw BC
  let D := CentreExt.centreTriangle 0 d
  let ψ := delta φ₁ φ₂
  let C := closureConstant k c m
  have hC : 0 < C := by dsimp [C, closureConstant]; linarith only [hCs, hCf]
  let a := d
  have ha : 0 < a := hd
  have had : a ≤ d := le_rfl
  have haD : a ∈ Icc 0 d := ⟨ha.le, had⟩
  have hsfull : a ∈ Icc 0 a := ⟨ha.le, le_rfl⟩
  change ClosureOn d a C Ω₁ Ω₂ r₁ r₂ φ₁ φ₂
  unfold ClosureOn
  have hBpos : ∀ s ∈ Icc 0 a, 0 ≤ scalarBulk D r₁ ψ s a := by
    intro s hs
    rw [← scalarBulk_restrict ha had hs H]
    exact scalarBulk_nonneg (H.restrict ha had) hs
  have hEbound : ∀ s ∈ Icc 0 a, fluxMax D r₁ ψ s a ≤ C * scalarBulk D r₁ ψ s a := by
    intro s hs
    have hi : fluxMax D r₁ ψ s a ≤ Cf * scalarBulk D r₁ ψ s a + sourceEnergy D r₁ r₂ φ₂ s a := hflux a haD s hs
    have hS : sourceEnergy D r₁ r₂ φ₂ s a ≤ Cs * scalarBulk D r₁ ψ s a := hsource a ha had hd1 s hs
    have hb := hBpos s hs
    change _ ≤ (1 + Cf + Cs) * _
    nlinarith only [hi, hS, hb]
  have hsmall : 2 * a * C ≤ 1 / 2 := by
    change C * a ≤ 1 / 8 at hCδ
    nlinarith only [hCδ]
  have hBzero : scalarBulk D r₁ ψ a a = 0 := by
    have hB := hBpos a hsfull
    have hbulk : scalarBulk D r₁ ψ a a ≤ 2 * a * fluxMax D r₁ ψ a a := gt18p_bulk_le_total_flux hd H haD
    have hE := hEbound a hsfull
    have hi := mul_le_mul_of_nonneg_left hE (show 0 ≤ 2 * a by positivity)
    have hj := mul_le_mul_of_nonneg_right hsmall hB
    nlinarith only [hB, hbulk, hi, hj]
  have hφ := (gt18p_scalar_zero_of_bulk_zero ha had H hBzero).2
  have hder := gt18p_scalar_derivatives_zero ha had H hφ
  obtain ⟨hrzero, hωzero⟩ := hgeozero a ha had hBzero
  have henergies : ∀ s ∈ Icc 0 a, scalarBulk D r₁ ψ s a = 0 ∧ fluxMax D r₁ ψ s a = 0 :=
    gt18p_scalar_energies_zero hd ha had H hφ
  constructor
  · intro s hs
    obtain ⟨hBs, hEs⟩ := henergies s hs
    have hYle := hgeom s hs
    change geometryMax D Ω₁ Ω₂ r₁ r₂ s a ≤ geometryConstant k c m * Real.sqrt (scalarBulk D r₁ ψ s a) at hYle
    rw [hBs, Real.sqrt_zero, mul_zero] at hYle
    have hYzero : geometryMax D Ω₁ Ω₂ r₁ r₂ s a = 0 :=
      hYle.antisymm (gt18p_components_le_geometry hd H haD hs).1
    have hEint : (∫ t in 0..s, fluxMax D r₁ ψ t a) = 0 := by
      have he : (∫ t in 0..s, fluxMax D r₁ ψ t a) = ∫ _t in 0..s, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hs.1] at ht
        exact (henergies t ⟨ht.1, ht.2.trans hs.2⟩).2
      simpa only [intervalIntegral.integral_zero] using he
    refine ⟨?_, ?_, ?_, hEs, hBs, hYzero⟩
    · change sourceEnergy D r₁ r₂ φ₂ s a ≤ C * scalarBulk D r₁ ψ s a
      have hSrc : sourceEnergy D r₁ r₂ φ₂ s a ≤ Cs * scalarBulk D r₁ ψ s a := hsource a ha had hd1 s hs
      simpa only [hBs, mul_zero] using hSrc
    · change fluxMax D r₁ ψ s a ≤ C * scalarBulk D r₁ ψ s a
      simp only [hEs, hBs, mul_zero, le_refl]
    · change C * scalarBulk D r₁ ψ s a ≤ C * (∫ t in 0..s, fluxMax D r₁ ψ t a) + C * a * fluxMax D r₁ ψ s a
      simp only [hBs, hEs, hEint, mul_zero, add_zero, le_refl]
  · intro p hp
    exact ⟨(hder p hp).1, (hder p hp).2, hφ hp, hrzero hp, hωzero hp⟩


end CriticalCollapse.Gt18U
