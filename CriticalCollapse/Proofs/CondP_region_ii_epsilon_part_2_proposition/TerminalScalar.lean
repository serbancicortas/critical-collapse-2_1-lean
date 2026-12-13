module

public import CriticalCollapse.Proofs.BdFam.Families
public import CriticalCollapse.Proofs.GammaCe.GammaFormula
public import CriticalCollapse.Proofs.DoubleNull.Diffeo

@[expose] public section

namespace CriticalCollapse.Cond

open Set BdFam BdBondi DoubleNull GammaCe

/-- Equal terminal radii and the scaled scalar trace give exactly scaled
first and second Bondi scalar derivatives, including both endpoints. -/
theorem regionIIEpsilonPart2_terminalScalar
    {D₀ D₂ : Set (ℝ × ℝ)} {Λ t a b ε : ℝ} (hab : a < b)
    {Ω₀ r₀ φ₀ Ω₂ r₂ φ₂ : ℝ × ℝ → ℝ} {χ χi : ℝ → ℝ}
    (h₀ : IsDoubleNullSolution 3 Λ D₀ Ω₀ r₀ φ₀)
    (h₂ : IsDoubleNullSolution 3 Λ D₂ Ω₂ r₂ φ₂)
    (hPos₀ : ∀ p ∈ D₀, 0 < partialV D₀ r₀ p)
    (hPos₂ : ∀ p ∈ D₂, 0 < partialV D₂ r₂ p)
    (hχ : IsIncrDiffeoOn 4 χ χi (Icc a b) (Icc (χ a) (χ b)))
    (hCone₀ : ∀ v ∈ Icc a b, (t,v) ∈ D₀)
    (hCone₂ : ∀ w ∈ Icc (χ a) (χ b), (t,w) ∈ D₂)
    (hTrace : ∀ v ∈ Icc a b, r₂ (t,χ v) = r₀ (t,v) ∧
      φ₂ (t,χ v) = (1 - ε) * φ₀ (t,v)) :
    ∀ v ∈ Icc a b, ∀ j : Fin 2,
      (KFamily.scalar j).value D₂ Ω₂ r₂ φ₂ (t,χ v) =
        (1 - ε) * (KFamily.scalar j).value D₀ Ω₀ r₀ φ₀ (t,v) := by
  have hPair {f₀ f₂ : ℝ × ℝ → ℝ} {s : ℝ}
      (hf₀ : DifferentiableOn ℝ f₀ D₀) (hf₂ : DifferentiableOn ℝ f₂ D₂)
      (hf : ∀ z ∈ Icc a b, f₂ (t,χ z) = s * f₀ (t,z))
      (v : ℝ) (hv : v ∈ Icc a b) :
      partialV D₂ f₂ (t,χ v) * derivWithin χ (Icc a b) v = s * partialV D₀ f₀ (t,v) := by
    have hD₂ := trace_hasDerivWithinAt hCone₂ (hf₂ _ (hCone₂ _ (hχ.mapsTo hv)))
    have hPull := hD₂.comp v (hχ.hasDerivWithinAt (by norm_num) hv) hχ.mapsTo
    have hD₀ := trace_hasDerivWithinAt hCone₀ (hf₀ _ (hCone₀ _ hv))
    exact (uniqueDiffOn_Icc hab _ hv).eq_deriv _
      hPull ((hD₀.const_mul s).congr_of_mem hf hv)
  have hr (v : ℝ) (hv : v ∈ Icc a b) :
      partialV D₂ r₂ (t,χ v) * derivWithin χ (Icc a b) v = partialV D₀ r₀ (t,v) := by
    simpa only [one_mul] using hPair (s := 1) (h₀.2.2.2.1.differentiableOn (by norm_num))
      (h₂.2.2.2.1.differentiableOn (by norm_num))
      (fun z hz => by rw [(hTrace z hz).1,one_mul]) v hv
  have hRad {f₀ f₂ : ℝ × ℝ → ℝ} {s : ℝ}
      (hf₀ : DifferentiableOn ℝ f₀ D₀) (hf₂ : DifferentiableOn ℝ f₂ D₂)
      (hf : ∀ z ∈ Icc a b, f₂ (t,χ z) = s * f₀ (t,z))
      (v : ℝ) (hv : v ∈ Icc a b) :
      radial D₂ r₂ f₂ (t,χ v) = s * radial D₀ r₀ f₀ (t,v) := by
    let J := derivWithin χ (Icc a b) v
    have hJ : J ≠ 0 := (hχ.derivWithin_pos (by norm_num) hv).ne'
    unfold radial
    rw [← mul_div_mul_right _ _ hJ, hPair hf₀ hf₂ hf v hv, hr v hv, mul_div_assoc]
  have hFirst := hRad (h₀.2.2.2.2.1.differentiableOn (by norm_num))
    (h₂.2.2.2.2.1.differentiableOn (by norm_num)) (fun z hz => (hTrace z hz).2)
  have hDiff {D : Set (ℝ × ℝ)} {O r φ : ℝ × ℝ → ℝ}
      (hs : IsDoubleNullSolution 3 Λ D O r φ)
      (hPos : ∀ p ∈ D, 0 < partialV D r p) :
      DifferentiableOn ℝ (radial D r φ) D := by
    have hφ : ContDiffOn ℝ 2 φ D := hs.2.2.2.2.1.of_le (by norm_num)
    have hr : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le (by norm_num)
    have hReg : ContDiffOn ℝ 1 (radial D r φ) D :=
      (contDiffOn_partialV (n := 1) hφ hs.2.1).div
        (contDiffOn_partialV (n := 1) hr hs.2.1) (fun p hp => (hPos p hp).ne')
    exact hReg.differentiableOn (by norm_num)
  have hSecond := hRad (hDiff h₀ hPos₀) (hDiff h₂ hPos₂) hFirst
  intro v hv j
  fin_cases j
  · exact hFirst v hv
  · exact hSecond v hv

end CriticalCollapse.Cond

#print axioms CriticalCollapse.Cond.regionIIEpsilonPart2_terminalScalar
