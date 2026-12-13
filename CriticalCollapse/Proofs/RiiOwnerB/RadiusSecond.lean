module

public import CriticalCollapse.Proofs.RiiOwnerB.WaveTransport

@[expose] public section

namespace CriticalCollapse.RiiOwnerB

open Set DoubleNull

/-- Graph node P:main-proposition-region-ii#dV2-r-and-du2-r (arXiv v1 L.1783–1791):
both exact second-radius identities, derived from the frozen Raychaudhuri equations.
The derivatives are within D, including one-sided points. -/
theorem raychaudhuri_secondPartials {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution 2 Λ D Ω2 r φ)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    partialU D (partialU D r) p =
      partialU D (fun q => Real.log (Ω2 q)) p * partialU D r p - r p * partialU D φ p ^ 2 ∧
    partialV D (partialV D r) p =
      partialV D (fun q => Real.log (Ω2 q)) p * partialV D r p - r p * partialV D φ p ^ 2 := by
  have hdΩ := (hsol.2.2.1.differentiableOn (by norm_num)) p hp
  have hΩ := (hsol.2.2.2.2.2.1 p hp).ne'
  have hinv := (hasDerivAt_inv hΩ).comp_hasFDerivWithinAt p hdΩ.hasFDerivWithinAt
  dsimp only [Function.comp_def] at hinv
  have hlog := hdΩ.hasFDerivWithinAt.log hΩ
  have hru := differentiableWithinAt_partialU
    (hsol.2.2.2.1.of_le (by norm_num)) hsol.2.1 hp
  have hrv := differentiableWithinAt_partialV
    (hsol.2.2.2.1.of_le (by norm_num)) hsol.2.1 hp
  have hinvu : partialU D (fun q => (Ω2 q)⁻¹) p = -(Ω2 p)⁻¹ ^ 2 * partialU D Ω2 p := by
    rw [partialU_eq_of_hasFDerivWithinAt hinv (hsol.2.1 p hp)]
    simp [partialU, inv_pow]
  have hinvv : partialV D (fun q => (Ω2 q)⁻¹) p = -(Ω2 p)⁻¹ ^ 2 * partialV D Ω2 p := by
    rw [partialV_eq_of_hasFDerivWithinAt hinv (hsol.2.1 p hp)]
    simp [partialV, inv_pow]
  have hlogu : partialU D (fun q => Real.log (Ω2 q)) p = (Ω2 p)⁻¹ * partialU D Ω2 p := by
    rw [partialU_eq_of_hasFDerivWithinAt hlog (hsol.2.1 p hp)]
    simp [partialU]
  have hlogv : partialV D (fun q => Real.log (Ω2 q)) p = (Ω2 p)⁻¹ * partialV D Ω2 p := by
    rw [partialV_eq_of_hasFDerivWithinAt hlog (hsol.2.1 p hp)]
    simp [partialV]
  have hRayU := (hsol.2.2.2.2.2.2 p hp).2.2.2.1
  have hRayV := (hsol.2.2.2.2.2.2 p hp).2.2.2.2
  rw [partialU_mul (hsol.2.1 p hp) hinv.differentiableWithinAt hru, hinvu] at hRayU
  rw [partialV_mul (hsol.2.1 p hp) hinv.differentiableWithinAt hrv, hinvv] at hRayV
  constructor
  · rw [hlogu]
    field_simp [hΩ] at hRayU ⊢
    nlinarith only [hRayU]
  · rw [hlogv]
    field_simp [hΩ] at hRayV ⊢
    nlinarith only [hRayV]

/-- Graph node P:main-proposition-region-ii#dV2-r-and-du2-r
(arXiv v1 L.1785–1791): the exact radius identities transfer all second derivatives
continuously to C0-minus once their first-derivative factors have been extended.
The output is a continuous extension of each derivative field; it does not assume
an already constructed C² solution on the closed region. -/
theorem radiusSecond_continuous_extensions {Λ : ℝ} {D P : Set (ℝ × ℝ)}
    {Ω2 r φ r₀ u₀ v₀ φu₀ φv₀ lu₀ lv₀ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 2 Λ D Ω2 r φ)
    (hr : ContinuousOn r₀ P) (hu : ContinuousOn u₀ P) (hv : ContinuousOn v₀ P)
    (hφu : ContinuousOn φu₀ P) (hφv : ContinuousOn φv₀ P)
    (hlu : ContinuousOn lu₀ P) (hlv : ContinuousOn lv₀ P)
    (er : EqOn r₀ r D) (eu : EqOn u₀ (partialU D r) D) (ev : EqOn v₀ (partialV D r) D)
    (eφu : EqOn φu₀ (partialU D φ) D) (eφv : EqOn φv₀ (partialV D φ) D)
    (elu : EqOn lu₀ (partialU D (fun q => Real.log (Ω2 q))) D)
    (elv : EqOn lv₀ (partialV D (fun q => Real.log (Ω2 q))) D) :
    ContinuousOn (fun p => lu₀ p * u₀ p - r₀ p * φu₀ p ^ 2) P ∧
      EqOn (fun p => lu₀ p * u₀ p - r₀ p * φu₀ p ^ 2) (partialU D (partialU D r)) D ∧
      ContinuousOn (fun p => lv₀ p * v₀ p - r₀ p * φv₀ p ^ 2) P ∧
      EqOn (fun p => lv₀ p * v₀ p - r₀ p * φv₀ p ^ 2) (partialV D (partialV D r)) D := by
  refine ⟨(hlu.mul hu).sub (hr.mul (hφu.pow 2)), ?_,
    (hlv.mul hv).sub (hr.mul (hφv.pow 2)), ?_⟩
  · intro p hp
    change lu₀ p * u₀ p - r₀ p * φu₀ p ^ 2 = _
    rw [elu hp, eu hp, er hp, eφu hp]
    exact (raychaudhuri_secondPartials hsol hp).1.symm
  · intro p hp
    change lv₀ p * v₀ p - r₀ p * φv₀ p ^ 2 = _
    rw [elv hp, ev hp, er hp, eφv hp]
    exact (raychaudhuri_secondPartials hsol hp).2.symm

end CriticalCollapse.RiiOwnerB
