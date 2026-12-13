module

public import CriticalCollapse.Proofs.B03265.CornerMetricSource
public import CriticalCollapse.Proofs.B03265.CornerWaveTransport

@[expose] public section
namespace CriticalCollapse.B03265
open Set Ode4 Bnc04b Bnc04c Bnc04d Defs146 CtxHol

/-- Graph node BNC09-03, first metric estimate:
the logarithmic-lapse gradient is bounded from its actual edge data
and the frozen wave equation on any closed corner rectangle. -/
theorem bnc0903_actual_omegaFirst_bounds {Λ u0 u1 v0 v1 A L O F : ℝ}
    (hu : u0 < u1) (hv : v0 < v1) {Ω2 r φ : ℝ × ℝ → ℝ}
    (hX : IsDoubleNullSolution 2 Λ (Icc u0 u1 ×ˢ Icc v0 v1) Ω2 r φ)
    (hL : 0 ≤ L) (hO : 0 ≤ O) (hF : 0 ≤ F) (hΛ : |Λ| ≤ L)
    (hΩ : ∀ p ∈ Icc u0 u1 ×ˢ Icc v0 v1, |Ω2 p| ≤ O)
    (hfirst : ∀ p ∈ Icc u0 u1 ×ˢ Icc v0 v1,
      |partialU (Icc u0 u1 ×ˢ Icc v0 v1) φ p| ≤ F ∧
      |partialV (Icc u0 u1 ×ˢ Icc v0 v1) φ p| ≤ F)
    (heU : ∀ u ∈ Icc u0 u1,
      |partialU (Icc u0 u1 ×ˢ Icc v0 v1) (fun q => Real.log (Ω2 q)) (u,v0)| ≤ A)
    (heV : ∀ v ∈ Icc v0 v1,
      |partialV (Icc u0 u1 ×ˢ Icc v0 v1) (fun q => Real.log (Ω2 q)) (u1,v)| ≤ A) :
    ∀ p ∈ Icc u0 u1 ×ˢ Icc v0 v1,
      |partialU (Icc u0 u1 ×ˢ Icc v0 v1) (fun q => Real.log (Ω2 q)) p| ≤
        A+(v1-v0)*(F^2+L*O/2) ∧
      |partialV (Icc u0 u1 ×ˢ Icc v0 v1) (fun q => Real.log (Ω2 q)) p| ≤
        A+(u1-u0)*(F^2+L*O/2) := by
  have hω := hX.2.2.1.log (fun p hp => (hX.2.2.2.2.2.1 p hp).ne')
  apply bnc0903_wave_first_bounds hu hv hω (by positivity) _ heU heV
  intro p hp
  have hb := bnc0903_mixedLogLapse_bound hX hp hΛ (hΩ p hp)
    (hfirst p hp).1 (hfirst p hp).2 hL hO hF hF
  simpa only [pow_two] using hb

/-- Graph node BNC09-03, second metric estimate:
C² regularity alone gives the two pure second log-lapse bounds from
actual bottom/right edge jets and the differentiated wave source. -/
theorem bnc0903_actual_omegaSecond_bounds {Λ u0 u1 v0 v1 A L O W F T : ℝ}
    (hu : u0 < u1) (hv : v0 < v1) {Ω2 r φ : ℝ × ℝ → ℝ}
    (hX : IsDoubleNullSolution 2 Λ (Icc u0 u1 ×ˢ Icc v0 v1) Ω2 r φ)
    (hL : 0 ≤ L) (hO : 0 ≤ O) (hW : 0 ≤ W) (hF : 0 ≤ F) (hT : 0 ≤ T)
    (hΛ : |Λ| ≤ L) (hΩ : ∀ p ∈ Icc u0 u1 ×ˢ Icc v0 v1, |Ω2 p| ≤ O)
    (hfirst : ∀ p ∈ Icc u0 u1 ×ˢ Icc v0 v1,
      |partialU (Icc u0 u1 ×ˢ Icc v0 v1) φ p| ≤ F ∧
      |partialV (Icc u0 u1 ×ˢ Icc v0 v1) φ p| ≤ F)
    (hwfirst : ∀ p ∈ Icc u0 u1 ×ˢ Icc v0 v1,
      |partialU (Icc u0 u1 ×ˢ Icc v0 v1) (fun q => Real.log (Ω2 q)) p| ≤ W ∧
      |partialV (Icc u0 u1 ×ˢ Icc v0 v1) (fun q => Real.log (Ω2 q)) p| ≤ W)
    (hsecond : ∀ p ∈ Icc u0 u1 ×ˢ Icc v0 v1,
      |partialU (Icc u0 u1 ×ˢ Icc v0 v1) (partialV (Icc u0 u1 ×ˢ Icc v0 v1) φ) p| ≤ T ∧
      |partialV (Icc u0 u1 ×ˢ Icc v0 v1) (partialV (Icc u0 u1 ×ˢ Icc v0 v1) φ) p| ≤ T ∧
      |partialU (Icc u0 u1 ×ˢ Icc v0 v1) (partialU (Icc u0 u1 ×ˢ Icc v0 v1) φ) p| ≤ T)
    (heU : ∀ u ∈ Icc u0 u1,
      |partialU (Icc u0 u1 ×ˢ Icc v0 v1)
        (partialU (Icc u0 u1 ×ˢ Icc v0 v1) (fun q => Real.log (Ω2 q))) (u,v0)| ≤ A)
    (heV : ∀ v ∈ Icc v0 v1,
      |partialV (Icc u0 u1 ×ˢ Icc v0 v1)
        (partialV (Icc u0 u1 ×ˢ Icc v0 v1) (fun q => Real.log (Ω2 q))) (u1,v)| ≤ A) :
    ∀ p ∈ Icc u0 u1 ×ˢ Icc v0 v1,
      |partialU (Icc u0 u1 ×ˢ Icc v0 v1)
        (partialU (Icc u0 u1 ×ˢ Icc v0 v1) (fun q => Real.log (Ω2 q))) p| ≤
        A+(v1-v0)*(2*F*T+L/2*O*W) ∧
      |partialV (Icc u0 u1 ×ˢ Icc v0 v1)
        (partialV (Icc u0 u1 ×ˢ Icc v0 v1) (fun q => Real.log (Ω2 q))) p| ≤
        A+(u1-u0)*(2*F*T+L/2*O*W) := by
  let D := Icc u0 u1 ×ˢ Icc v0 v1
  have hω : ContDiffOn ℝ 2 (fun q => Real.log (Ω2 q)) D :=
    hX.2.2.1.log (fun p hp => (hX.2.2.2.2.2.1 p hp).ne')
  have hcl : D ⊆ closure (interior D) :=
    (bn08_rectangle_calculus ordConnected_Icc ordConnected_Icc
      ⟨u0,⟨le_rfl,hu.le⟩,u1,⟨hu.le,le_rfl⟩,hu.ne⟩
      ⟨v0,⟨le_rfl,hv.le⟩,v1,⟨hv.le,le_rfl⟩,hv.ne⟩).2
  have heq : EqOn (partialU D (partialV D (fun q => Real.log (Ω2 q))))
      (omegaForcing Λ D Ω2 φ) D := by
    intro p hp
    have he := (hX.2.2.2.2.2.2 p hp).2.2.1
    dsimp only [omegaForcing]
    linarith
  apply bnc0903_wave_second_bounds hu hv hω (bnc0903_omegaSource_regular hX)
    heq (by positivity) _ heU heV
  intro p hp
  have hVU : |partialV D (partialU D φ) p| ≤ T := by
    rw [Calc.partialV_partialU_comm hX.2.1 hcl hX.2.2.2.2.1 hp]
    exact (hsecond p hp).1
  exact bnc0903_omegaSource_gradient_bound hX hp hL hO hW hF hT hΛ (hΩ p hp)
    (hwfirst p hp).1 (hwfirst p hp).2 (hfirst p hp).1 (hfirst p hp).2
    (hsecond p hp).2.2 (hsecond p hp).1 hVU (hsecond p hp).2.1

end CriticalCollapse.B03265
