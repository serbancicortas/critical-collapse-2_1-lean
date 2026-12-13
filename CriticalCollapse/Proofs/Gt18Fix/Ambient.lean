module

public import CriticalCollapse.Proofs.Gt18Fix.Source
public import CriticalCollapse.Proofs.Gt18Fix.FluxBounds

@[expose] public section

namespace CriticalCollapse.Gt18Fix

open Set MeasureTheory DoubleNull Gt18p Analysis

/-- Graph node GT-18p#source-L2-gronwall-closure: all four quantities computed after the initial restriction equal
the quantities formed with the original within-domain derivatives. Thus
shrinking to derive positivity does not change the claimed energies or norm. -/
theorem gt18p_ambient_quantities {Λ w d a s : ℝ} (hw : 0 < w) (hwd : w ≤ d)
    (_ha : 0 < a) (haw : a ≤ w) (hs : s ∈ Icc 0 a)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (H : SourceComparison Λ d Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) :
    scalarBulk (CentreExt.centreTriangle 0 w) r₁ (delta φ₁ φ₂) s a =
      scalarBulk (CentreExt.centreTriangle 0 d) r₁ (delta φ₁ φ₂) s a ∧
    sourceEnergy (CentreExt.centreTriangle 0 w) r₁ r₂ φ₂ s a =
      sourceEnergy (CentreExt.centreTriangle 0 d) r₁ r₂ φ₂ s a ∧
    fluxMax (CentreExt.centreTriangle 0 w) r₁ (delta φ₁ φ₂) s a =
      fluxMax (CentreExt.centreTriangle 0 d) r₁ (delta φ₁ φ₂) s a ∧
    geometryMax (CentreExt.centreTriangle 0 w) Ω₁ Ω₂ r₁ r₂ s a =
      geometryMax (CentreExt.centreTriangle 0 d) Ω₁ Ω₂ r₁ r₂ s a := by
  let D := CentreExt.centreTriangle 0 d
  let Q := CentreExt.centreTriangle 0 w
  have hsub : Q ⊆ D := fun p hp => ⟨hp.1, hp.2.1, hp.2.2.trans hwd⟩
  have hQu := CentreExt.uniqueDiffOn_centreTriangle hw
  have eU : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 f D → EqOn (partialU Q f) (partialU D f) Q := by
    intro f hf p hp
    exact Model2.partialU_subset hsub hQu hp (hf.differentiableOn (by norm_num) p (hsub hp))
  have eV : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 f D → EqOn (partialV Q f) (partialV D f) Q := by
    intro f hf p hp
    exact Model2.partialV_subset hsub hQu hp (hf.differentiableOn (by norm_num) p (hsub hp))
  have eUV : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 f D → ∀ p ∈ Q,
      partialU Q (partialV Q f) p = partialU D (partialV D f) p := by
    intro f hf p hp
    rw [partialU_congr (eV hf) hp]
    exact Model2.partialU_subset hsub hQu hp (differentiableWithinAt_partialV hf H.left.2.1 (hsub hp))
  have hψ : ContDiffOn ℝ 2 (delta φ₁ φ₂) D := H.left.2.2.2.2.1.sub H.right.2.2.2.2.1
  have hr : ContDiffOn ℝ 2 (delta r₁ r₂) D :=
    (H.left.2.2.2.1.of_le (by norm_num)).sub (H.right.2.2.2.1.of_le (by norm_num))
  have hφ : ContDiffOn ℝ 2 φ₂ D := H.right.2.2.2.2.1
  have eS : EqOn (scalarSource Q r₁ r₂ φ₂) (scalarSource D r₁ r₂ φ₂) Q := by
    intro p hp
    unfold scalarSource
    rw [eUV hφ p hp, eU hr hp, eV hr hp, eU hφ hp, eV hφ hp]
  have haQ : CentreExt.centreTriangle 0 a ⊆ Q := fun p hp => ⟨hp.1, hp.2.1, hp.2.2.trans haw⟩
  have hpQ : pastTriangle s a ⊆ Q := (pastTriangle_subset s a).trans haQ
  have hF : ∀ p ∈ Q, weightedFlux Q r₁ (delta φ₁ φ₂) p.1 p.2 =
      weightedFlux D r₁ (delta φ₁ φ₂) p.1 p.2 := by
    intro p hp
    unfold weightedFlux
    congr 1
    · apply intervalIntegral.integral_congr
      intro y hy
      rw [uIcc_of_le hp.2.1] at hy
      change r₁ (p.1, y) * partialV Q (delta φ₁ φ₂) (p.1, y) ^ 2 =
        r₁ (p.1, y) * partialV D (delta φ₁ φ₂) (p.1, y) ^ 2
      rw [eV hψ (show (p.1, y) ∈ Q from ⟨hp.1, hy.1, hy.2.trans hp.2.2⟩)]
    · apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hp.1] at hx
      change r₁ (x, p.2) * partialU Q (delta φ₁ φ₂) (x, p.2) ^ 2 =
        r₁ (x, p.2) * partialU D (delta φ₁ φ₂) (x, p.2) ^ 2
      rw [eU hψ (show (x, p.2) ∈ Q from ⟨hx.1, hx.2.trans hp.2.1, hp.2.2⟩)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold scalarBulk
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hs.1] at hu
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le (hu.2.trans hs.2)] at hv
    have hp : (u, v) ∈ Q := haQ ⟨hu.1, hv.1, hv.2⟩
    change r₁ (u, v) * (partialU Q (delta φ₁ φ₂) (u, v) ^ 2 +
      partialV Q (delta φ₁ φ₂) (u, v) ^ 2) = _
    rw [eU hψ hp, eV hψ hp]
  · unfold sourceEnergy
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hs.1] at hu
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le (hu.2.trans hs.2)] at hv
    have hp : (u, v) ∈ Q := haQ ⟨hu.1, hv.1, hv.2⟩
    change scalarSource Q r₁ r₂ φ₂ (u, v) ^ 2 / r₁ (u, v) = _
    rw [eS hp]
  · unfold fluxMax
    apply congrArg sSup
    apply image_congr
    intro p hp
    exact hF p (hpQ hp)
  · unfold geometryMax
    apply congrArg sSup
    apply image_congr
    intro p hp
    rw [eV hr (hpQ hp)]

end CriticalCollapse.Gt18Fix
