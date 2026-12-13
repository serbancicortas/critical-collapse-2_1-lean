module

public import CriticalCollapse.Proofs.Gt18Fix.Closure
public import CriticalCollapse.Proofs.Gt18Fix.Ambient

@[expose] public section

namespace CriticalCollapse.Gt18Fix

open Set MeasureTheory DoubleNull Gt18p Analysis

/-- Graph node GT-18p#source-L2-gronwall-closure:
under only the source comparison hypotheses, derive strict radius positivity on
an initial local width from the positive radial derivative near Γ, close the
source L² and energy estimates there, and return every conclusion using the
original frozen within-domain derivatives. Constants precede all smaller widths. -/
theorem gt18p_sourceL2GronwallClosure {Λ d : ℝ} (hd : 0 < d)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (H : SourceComparison Λ d Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) :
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
  obtain ⟨w, hw, hwd, Hw⟩ := gt18p_sourceComparison_local hd H
  obtain ⟨δ₁, hδ₁, C, hC, hδw, hδ1, hsmall, hclose⟩ :=
    Analysis.gt18p_sourceL2GronwallClosure hw Hw
  refine ⟨δ₁, hδ₁, C, hC, hδw.trans hwd, hδ1, hsmall, ?_⟩
  intro a ha haδ
  have haw := haδ.trans hδw
  obtain ⟨henergies, hfields⟩ := hclose a ha haδ
  constructor
  · intro s hs
    obtain ⟨hB, hS, hE, hY⟩ := gt18p_ambient_quantities hw hwd ha haw hs H
    have hEI : (∫ t in 0..s, fluxMax (CentreExt.centreTriangle 0 w) r₁ (delta φ₁ φ₂) t a) =
        ∫ t in 0..s, fluxMax (CentreExt.centreTriangle 0 d) r₁ (delta φ₁ φ₂) t a := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hs.1] at ht
      exact (gt18p_ambient_quantities hw hwd ha haw ⟨ht.1, ht.2.trans hs.2⟩ H).2.2.1
    simpa only [hB, hS, hE, hY, hEI] using henergies s hs
  · intro p hp
    have hpw : p ∈ CentreExt.centreTriangle 0 w := ⟨hp.1, hp.2.1, hp.2.2.trans haw⟩
    have hsub : CentreExt.centreTriangle 0 w ⊆ CentreExt.centreTriangle 0 d :=
      fun q hq => ⟨hq.1, hq.2.1, hq.2.2.trans hwd⟩
    have hψ : ContDiffOn ℝ 2 (delta φ₁ φ₂) (CentreExt.centreTriangle 0 d) :=
      H.left.2.2.2.2.1.sub H.right.2.2.2.2.1
    have hdif := hψ.differentiableOn (by norm_num) p (hsub hpw)
    have eU := Model2.partialU_subset hsub (CentreExt.uniqueDiffOn_centreTriangle hw) hpw hdif
    have eV := Model2.partialV_subset hsub (CentreExt.uniqueDiffOn_centreTriangle hw) hpw hdif
    simpa only [eU, eV] using hfields p hp

/-- Graph node GT-18p: two classical C²
regular-centre solutions with the same cone data coincide on every triangle
below a common positive threshold. Only the source radial positivity near Γ is
assumed; off-centre radius positivity is proved on the initial local width. -/
theorem gt18p_localUniqueness {Λ d : ℝ} (hd : 0 < d)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (H : SourceComparison Λ d Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) :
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

end CriticalCollapse.Gt18Fix
