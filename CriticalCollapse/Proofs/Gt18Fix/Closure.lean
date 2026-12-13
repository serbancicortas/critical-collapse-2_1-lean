module

public import CriticalCollapse.Proofs.Gt18Fix.SourceL2
public import CriticalCollapse.Proofs.Gt18Fix.ScalarConsequences
public import CriticalCollapse.Proofs.Gt18Fix.GeometryZero

@[expose] public section

/-!
Internal closure on a triangle where strict radius positivity has already been
established. The source-facing theorems are in `Gt18Fix.LocalClosure`: they
construct this comparison on a smaller width from the source radial derivative
hypothesis, then transport all quantities to the original derivative domain.
The analytic helpers here are copied from with owned imports and namespace.
-/

namespace CriticalCollapse.Gt18Fix.Analysis

open Set MeasureTheory DoubleNull Gt18p

/-- Graph node GT-18p#source-L2-gronwall-closure:
the exact source has an L²(1/r) bound by scalar bulk energy, the actual flux and
bulk energies close to zero on a common positive local width, and the scalar,
radius and logarithmic lapse differences all vanish. Constants are fixed from
the ambient classical comparison before every smaller triangle. The total-flux
absorption estimate proves the zero-energy conclusion directly on this local
width; `gt18p_gronwall_absorb` also supplies the source's Gronwall absorption lemma. -/
theorem gt18p_sourceL2GronwallClosure {Λ d : ℝ} (hd : 0 < d)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (H : CentreComparison Λ d Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) :
    ∃ δ₁ > 0, ∃ C > 0, δ₁ ≤ d ∧ δ₁ ≤ 1 ∧ C * δ₁ ≤ 1 / 2 ∧
      ∀ a, 0 < a → a ≤ δ₁ →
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
        delta (fun q => Real.log (Ω₁ q)) (fun q => Real.log (Ω₂ q)) p = 0) := by
  obtain ⟨δs, hδs, Cs, hCs, hδsd, hδs1, hsource⟩ := gt18p_source_L2 hd H
  obtain ⟨Cf, hCf, hflux⟩ := gt18p_fluxMax_le_bulk_source hd H
  obtain ⟨δg, hδg, hδgd, hδg1, hgeozero⟩ := gt18p_geometry_zero_of_bulk_zero hd H
  obtain ⟨δy, hδy, Ky, hKy, hδyd, hδy1, hgeom⟩ := gt18p_geometry_uniform hd H
  let D := CentreExt.centreTriangle 0 d
  let ψ := delta φ₁ φ₂
  let C := 1 + Cf + Cs
  have hC : 0 < C := by dsimp [C]; linarith only [hCf, hCs]
  let δ₁ := min δs (min δg (min δy (1 / (8 * C))))
  have hδ : 0 < δ₁ := lt_min hδs (lt_min hδg (lt_min hδy (by positivity)))
  have hδs' : δ₁ ≤ δs := min_le_left _ _
  have hδg' : δ₁ ≤ δg := (min_le_right _ _).trans (min_le_left _ _)
  have hδy' : δ₁ ≤ δy := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδε : δ₁ ≤ 1 / (8 * C) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hCδ : C * δ₁ ≤ 1 / 8 := by
    have hh := mul_le_mul_of_nonneg_left hδε hC.le
    have he : C * (1 / (8 * C)) = (1 / 8 : ℝ) := by field_simp [hC.ne']
    exact hh.trans_eq he
  refine ⟨δ₁, hδ, C, hC, hδs'.trans hδsd, hδs'.trans hδs1, by linarith only [hCδ], ?_⟩
  intro a ha haδ
  have haδs := haδ.trans hδs'
  have had := haδs.trans hδsd
  have haD : a ∈ Icc 0 d := ⟨ha.le, had⟩
  have hsfull : a ∈ Icc 0 a := ⟨ha.le, le_rfl⟩
  have hBpos : ∀ s ∈ Icc 0 a, 0 ≤ scalarBulk D r₁ ψ s a := by
    intro s hs
    rw [← scalarBulk_restrict ha had hs H]
    exact scalarBulk_nonneg (H.restrict ha had) hs
  have hEbound : ∀ s ∈ Icc 0 a, fluxMax D r₁ ψ s a ≤ C * scalarBulk D r₁ ψ s a := by
    intro s hs
    have hi : fluxMax D r₁ ψ s a ≤ Cf * scalarBulk D r₁ ψ s a + sourceEnergy D r₁ r₂ φ₂ s a := hflux a haD s hs
    have hS : sourceEnergy D r₁ r₂ φ₂ s a ≤ Cs * scalarBulk D r₁ ψ s a := hsource a ha haδs s hs
    have hb := hBpos s hs
    dsimp [C]
    nlinarith only [hi, hS, hb]
  have hsmall : 2 * a * C ≤ 1 / 2 := by
    have hi := mul_le_mul_of_nonneg_left haδ hC.le
    nlinarith only [hi, hCδ]
  have hBzero : scalarBulk D r₁ ψ a a = 0 := by
    have hB := hBpos a hsfull
    have hbulk : scalarBulk D r₁ ψ a a ≤ 2 * a * fluxMax D r₁ ψ a a := gt18p_bulk_le_total_flux hd H haD
    have hE := hEbound a hsfull
    have hi := mul_le_mul_of_nonneg_left hE (show 0 ≤ 2 * a by positivity)
    have hj := mul_le_mul_of_nonneg_right hsmall hB
    nlinarith only [hB, hbulk, hi, hj]
  have hφ := (gt18p_scalar_zero_of_bulk_zero ha had H hBzero).2
  have hder := gt18p_scalar_derivatives_zero ha had H hφ
  obtain ⟨hrzero, hωzero⟩ := hgeozero a ha (haδ.trans hδg') hBzero
  have henergies : ∀ s ∈ Icc 0 a, scalarBulk D r₁ ψ s a = 0 ∧ fluxMax D r₁ ψ s a = 0 :=
    gt18p_scalar_energies_zero hd ha had H hφ
  constructor
  · intro s hs
    obtain ⟨hBs, hEs⟩ := henergies s hs
    have hYle := hgeom a ha (haδ.trans hδy') s hs
    rw [geometryMax_restrict ha had H, scalarBulk_restrict ha had hs H] at hYle
    change geometryMax D Ω₁ Ω₂ r₁ r₂ s a ≤ Ky * Real.sqrt (scalarBulk D r₁ ψ s a) at hYle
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
      have hSrc : sourceEnergy D r₁ r₂ φ₂ s a ≤ Cs * scalarBulk D r₁ ψ s a := hsource a ha haδs s hs
      simpa only [hBs, mul_zero] using hSrc
    · change fluxMax D r₁ ψ s a ≤ C * scalarBulk D r₁ ψ s a
      simp only [hEs, hBs, mul_zero, le_refl]
    · change C * scalarBulk D r₁ ψ s a ≤ C * (∫ t in 0..s, fluxMax D r₁ ψ t a) + C * a * fluxMax D r₁ ψ s a
      simp only [hBs, hEs, hEint, mul_zero, add_zero, le_refl]
  · intro p hp
    exact ⟨(hder p hp).1, (hder p hp).2, hφ hp, hrzero hp, hωzero hp⟩

/-- Graph node GT-18p#source-L2-gronwall-closure:
the closed local triangle has identical actual fields, including the positive
squared lapse used by the frozen solution carrier. -/
theorem gt18p_local_uniqueness {Λ d : ℝ} (hd : 0 < d)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (H : CentreComparison Λ d Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) :
    ∃ δ₁ > 0, δ₁ ≤ d ∧ ∀ a, 0 < a → a ≤ δ₁ →
      EqOn r₁ r₂ (CentreExt.centreTriangle 0 a) ∧
      EqOn Ω₁ Ω₂ (CentreExt.centreTriangle 0 a) ∧
      EqOn φ₁ φ₂ (CentreExt.centreTriangle 0 a) := by
  obtain ⟨δ₁, hδ, C, hC, hδd, hδ1, hsmall, hclose⟩ := gt18p_sourceL2GronwallClosure hd H
  refine ⟨δ₁, hδ, hδd, ?_⟩
  intro a ha haδ
  have hpzero := (hclose a ha haδ).2
  refine ⟨fun p hp => sub_eq_zero.1 (hpzero p hp).2.2.2.1, ?_,
    fun p hp => sub_eq_zero.1 (hpzero p hp).2.2.1⟩
  intro p hp
  have hpD : p ∈ CentreExt.centreTriangle 0 d := ⟨hp.1, hp.2.1, hp.2.2.trans (haδ.trans hδd)⟩
  exact Real.log_injOn_pos (H.left.2.2.2.2.2.1 p hpD) (H.right.2.2.2.2.2.1 p hpD)
    (sub_eq_zero.1 (hpzero p hp).2.2.2.2)

end CriticalCollapse.Gt18Fix.Analysis
